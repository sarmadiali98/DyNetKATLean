"""Verify that archived timing records cover the declared experiment."""
import argparse
import collections
import csv
import hashlib
import json
import pathlib
import re


def audit(directory):
    manifest = json.loads((directory / "manifest.json").read_text())
    with (directory / "raw.csv").open() as file:
        groups = collections.defaultdict(list)
        for row in csv.DictReader(file):
            groups[row["mode"], row["case"], row["engine"], int(row["block"])].append(row)
    remaining = set(groups)
    counts = collections.Counter()

    def verify(mode, key, engine, block, phases, expected):
        identity = mode, key, engine, block
        rows = groups[identity]
        remaining.remove(identity)
        statuses = {row["status"] for row in rows}
        orders = {int(row["order"]) for row in rows}
        assert orders == {int((block + case_number) % 2 == (engine == "lean"))}
        assert len(statuses) == 1 and statuses <= {"ok", "timeout"}, (identity, statuses)
        stdout_path = directory / "logs" / f"{mode}-{block}-{key}-{engine}.stdout"
        stdout = stdout_path.read_text().splitlines()
        if statuses == {"ok"}:
            assert len(rows) == len(phases) == len(stdout), identity
            assert all(row["exit"] == "0" for row in rows), identity
        else:
            assert len(stdout) < len(phases), identity
            assert all(not row["exit"] for row in rows), identity
        counts[(mode, engine, rows[0]["status"])] += 1
        for i, (row, line) in enumerate(zip(rows, stdout, strict=bool(stdout))):
            parsed = re.fullmatch(r"(true|false),(\d+),(\d+)", line)
            assert parsed and parsed.groups() == (
                row["verdict"], row["parse_ns"], row["check_ns"]), identity
            assert row["verdict"] == expected and int(row["check_ns"]) > 0, identity
            assert row["phase"] == phases[i] and int(row["sample"]) == i, identity
            assert int(row["process_wall_ns"]) >= int(row["check_ns"]), identity
        return rows[0]

    for case_number, case in enumerate(manifest["cases"]):
        key = case["case"]
        expected = str(case["expected"]).lower()
        path = directory / "inputs" / f"{key}.postfix"
        assert hashlib.sha256(path.read_bytes()).hexdigest() == case["sha256"], key
        gates = [verify("gate", key, engine, 0, ["gate"], expected)
                 for engine in ("lean", "katch")]
        warm = all(row["status"] == "ok" and
                   int(row["check_ns"]) <= manifest["warm_gate_check_ns"] for row in gates)
        for block in range(1, manifest["blocks"] + 1):
            for engine in ("lean", "katch"):
                verify("cold", key, engine, block, ["measure"], expected)
                if warm:
                    phases = ["warmup"] * manifest["warmup"] + ["measure"] * manifest["samples"]
                    verify("warm", key, engine, block, phases, expected)
    assert not remaining, remaining
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=pathlib.Path)
    args = parser.parse_args()
    for (mode, engine, status), count in sorted(audit(args.directory).items()):
        print(mode, engine, status, count)


if __name__ == "__main__":
    main()
