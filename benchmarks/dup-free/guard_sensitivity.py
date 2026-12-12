"""Repeat the fresh-process graph cases without the redundant domain guard."""
import argparse
import csv
import json
import pathlib
import random
import re

from run import collect, concrete_oracle, declared_cases, digest, postfix


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("campaign", type=pathlib.Path)
    parser.add_argument("output", type=pathlib.Path)
    args = parser.parse_args()
    source = args.campaign.resolve()
    out = args.output.resolve()
    manifest = json.loads((source / "manifest.json").read_text())
    katch = pathlib.Path(manifest["katch_source"]).resolve()
    lean_binary = pathlib.Path(manifest["commands"]["lean"][-1])
    assert digest(lean_binary) == manifest["lean_binary_sha256"]
    assert digest(pathlib.Path(manifest["jar"])) == manifest["katch_jar_sha256"]
    out.mkdir()
    inputs = out / "inputs"
    logs = out / "logs"
    inputs.mkdir()
    logs.mkdir()
    cases = []
    for family, name, fields, values, p, equal, different in declared_cases(katch):
        if family == "pipeline":
            continue
        assert fields == 1
        # Graph operands already limit the only field to the ingress
        # singleton, or denote zero. No execution can enter from outside D.
        oracle = concrete_oracle(fields, values)
        for expected, q in [(True, equal), (False, different)]:
            assert (oracle(p) == oracle(q)) == expected
            key = f"{family}-{name}-{'eq' if expected else 'ne'}"
            path = inputs / f"{key}.postfix"
            path.write_text(f"{fields}\n{values}\n{' '.join(postfix(p))}\n{' '.join(postfix(q))}\n")
            cases.append((key, str(expected).lower(), path, digest(path)))
    random.Random(manifest["seed"]).shuffle(cases)
    failed = False
    with (out / "raw.csv").open("w") as file:
        writer = csv.writer(file)
        writer.writerow(("case", "input_sha256", "engine", "order", "expected", "status",
                         "verdict", "parse_ns", "check_ns", "process_wall_ns", "exit"))
        for i, (key, expected, path, sha) in enumerate(cases):
            engines = ("lean", "katch") if i % 2 == 0 else ("katch", "lean")
            for order, engine in enumerate(engines):
                cmd = manifest["commands"][engine] + [str(path), "1"]
                stdout, exit_code, timeout, wall = collect(
                    cmd, manifest["timeout"], logs / f"{key}-{engine}")
                match = re.fullmatch(r"(true|false),(\d+),(\d+)\n", stdout)
                if timeout:
                    status = "timeout"
                elif exit_code or not match:
                    status = "error"
                else:
                    status = "ok" if match[1] == expected else "mismatch"
                failed |= status in ("error", "mismatch")
                writer.writerow((key, sha, engine, order, expected, status,
                                 *(match.groups() if match else ("", "", "")), wall, exit_code))
                file.flush()
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
