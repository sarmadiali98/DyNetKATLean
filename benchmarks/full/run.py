#!/usr/bin/env python3
"""Compare the full NetKAT checkers on one CPU, without a deadline."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
ENGINES = ("reference", "symbolic", "katch")
KATCH_REVISION = "1af6d337bd45d3d95a32efd89b32fbdd76ee7efa"


def combine(op, first, *rest):
    for term in rest:
        first = f"{first} {term} {op}"
    return first


def seq(*terms):
    return combine("seq", *terms)


def union(*terms):
    return combine("union", *terms)


def star(term):
    return f"{term} star"


def write(value, field=0):
    return f"set:{field}:{value}"


def test(value, field=0):
    return f"test:{field}:{value}"


def cases():
    # Transcribe the three e4/e5/e6 programs, preserving their constants.
    cycle_edges = [seq(test(x), write(y)) for x, y in [(1, 2), (2, 3), (3, 1)]]
    e4 = star(seq(union(*cycle_edges), "dup"))
    e5 = star(union(*(seq(edge, "dup") for edge in cycle_edges)))
    e6 = union(e4, e5)
    yield "upstream-e4-vs-e5", "KATch e4.nk and e5.nk", 1, 4, e4, e5, True
    yield "upstream-e4-vs-e6", "KATch e4.nk and e6.nk", 1, 4, e4, e6, True
    yield "upstream-cycle-delete-dup", "KATch e4.nk, generated right operand", 1, 4, e4, star(union(*cycle_edges)), False

    prefix = star(union(write(4), write(2), "dup"))
    yield "upstream-small-commute-after-star", "nkpl/tests/small.nkpl:18", 1, 5, (
        seq(prefix, "dup", test(2))
    ), seq(prefix, test(2), "dup"), True
    tested_dup = seq(test(3), "dup")
    yield "upstream-small-nonempty-history", "nkpl/tests/small.nkpl:21", 1, 4, (
        seq(tested_dup, star(tested_dup))
    ), "zero", False
    yield "upstream-small-dup-vs-same-output", "nkpl/tests/small.nkpl:108", 1, 2, (
        seq(write(1), "dup")
    ), write(1), False
    walk = star(union(seq(test(1), write(2), "dup"), seq(test(2), write(3), "dup")))
    yield "upstream-test-reachable-history", "nkpl/tests/test.nkpl:1", 1, 4, (
        seq(test(1), walk, test(3))
    ), "zero", False

    yield "snapshot-before-vs-after", "generated", 1, 2, seq("dup", write(1)), seq(write(1), "dup"), False
    yield "same-final-different-order", "generated", 1, 2, (
        seq(write(0), "dup", write(1), "dup", write(1))
    ), seq(write(1), "dup", write(0), "dup", write(1)), False
    yield "guard-blocks-snapshot", "generated", 1, 2, seq(write(1), test(0), "dup"), "zero", True
    yield "dup-star-unfold", "generated", 1, 2, star("dup"), union("one", seq("dup", star("dup"))), True
    bounded = "one"
    for _ in range(12):
        bounded = union("one", seq("dup", bounded))
    yield "dup-star-vs-12", "generated", 1, 2, star("dup"), bounded, False
    for n in (4, 8, 16):
        hops = [seq(test(v), write(v + 1)) for v in range(n - 1)]
        chain = seq(test(0), star(union(*hops)), "dup")
        direct = seq(test(0), union(*(write(v) for v in range(n))), "dup")
        missing = seq(test(0), union(*(write(v) for v in range(n - 1))), "dup")
        yield f"silent-chain-{n}", "generated", 1, n, chain, direct, True
        yield f"silent-chain-missing-{n}", "generated", 1, n, chain, missing, False
    for d in (2, 3):
        choices = [union(write(0, f), write(1, f)) for f in range(d)]
        factored = seq(*choices, "dup")
        expanded = union(*(seq(*(write((v >> f) & 1, f) for f in range(d)), "dup")
                           for v in range(1 << d)))
        yield f"snapshot-branch-{d}", "generated", d, 2, factored, expanded, True


def domain_guard(fields, values):
    return seq(*(union(*(test(v, f) for v in range(values))) for f in range(fields)))


def parse_rows(lines, count, expected):
    rows = []
    for line in lines:
        verdict, parse_ns, check_ns = line.strip().split(",")
        if verdict != str(expected).lower():
            raise RuntimeError(f"Wrong verdict {verdict}; expected {expected}")
        rows.append((verdict, int(parse_ns), int(check_ns)))
    if len(rows) != count:
        raise RuntimeError(f"Expected {count} observations, got {len(rows)}")
    return rows


def output(command):
    return subprocess.check_output(command, stderr=subprocess.STDOUT, text=True).strip()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("katch", type=Path, help="Built KATch checkout at the pinned revision")
    parser.add_argument("out", type=Path)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--warmup", type=int, default=150)
    parser.add_argument("--samples", type=int, default=7)
    parser.add_argument("--regions", action="store_true", help="Also time the symbolic outer search")
    parser.add_argument("--baseline-regions", type=Path, help="Earlier native executable for a paired comparison")
    args = parser.parse_args()
    engines = (*ENGINES, "regions") if args.regions else ENGINES
    baseline = args.baseline_regions.resolve() if args.baseline_regions else None
    if baseline is not None:
        if not args.regions or not os.access(baseline, os.X_OK):
            parser.error("--baseline-regions requires --regions and an executable")
        engines = (*engines, "baseline_regions")
    if args.warmup < 1 or args.samples < 1:
        parser.error("warmup and samples must be positive")
    katch = args.katch.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    inputs = out / "inputs"
    inputs.mkdir(exist_ok=True)
    revision = output(["git", "-C", katch, "rev-parse", "HEAD"])
    if revision != KATCH_REVISION:
        raise ValueError(f"Expected KATch {KATCH_REVISION}, got {revision}")
    jar, = katch.glob("target/scala-*/*assembly*.jar")
    lean = ROOT / "lean/.lake/build/bin/netkat-full-bench"
    subprocess.run(["javac", "-cp", jar, "-d", out, HERE / "FullKatch.java"], check=True)
    task = ["taskset", "-c", str(args.cpu)]
    java = [*task, "java", "-cp", f"{out}:{jar}", "FullKatch"]
    workload = []
    for name, source, fields, values, p, q, expected in cases():
        path = inputs / f"{name}.postfix"
        guard = domain_guard(fields, values)
        path.write_text(f"{fields}\n{values}\n{seq(guard, p)}\n{seq(guard, q)}\n")
        workload.append((name, source, path, expected))
    manifest = {
        "katch_commit": revision, "jar_sha256": digest(jar),
        "lean_executable_sha256": digest(lean), "java": output(["java", "-version"]),
        "lean": (ROOT / "lean/lean-toolchain").read_text().strip(),
        "cpu": args.cpu, "host": platform.platform(), "cpu_model": output(["lscpu"]),
        "engines": engines,
        "warmup_per_case_katch": args.warmup, "samples_per_engine_case": args.samples,
        "workload": [{"case": name, "source": source, "sha256": digest(path), "expected": expected}
                     for name, source, path, expected in workload],
    }
    if baseline is not None:
        manifest["baseline_executable_sha256"] = digest(baseline)
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    with (out / "observations.csv").open("w", newline="") as raw, \
         (out / "jvm.stderr").open("w") as jvm_log:
        writer = csv.writer(raw)
        writer.writerow(("case", "source", "engine", "sample", "verdict", "parse_ns", "check_ns"))
        summaries = []
        with subprocess.Popen(java, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=jvm_log,
                              text=True) as jvm:
            def katch_rows(path, count, expected):
                jvm.stdin.write(f"{path}\t{count}\n")
                jvm.stdin.flush()
                lines = []
                for line in jvm.stdout:
                    if line.strip() == "END":
                        return parse_rows(lines, count, expected)
                    lines.append(line)
                raise RuntimeError(f"KATch exited on {path}; see {out / 'jvm.stderr'}")

            try:
                for _, _, path, expected in workload:
                    katch_rows(path, args.warmup, expected)
                for name, source, path, expected in workload:
                    measurements = {engine: [] for engine in engines}
                    for sample in range(args.samples):
                        offset = sample % len(engines)
                        for engine in (*engines[offset:], *engines[:offset]):
                            if engine == "katch":
                                rows = katch_rows(path, 1, expected)
                            else:
                                binary, mode = (baseline, "regions") if engine == "baseline_regions" else (lean, engine)
                                command = [*task, binary, mode, path, "1"]
                                rows = parse_rows(output(command).splitlines(), 1, expected)
                            verdict, parse_ns, check_ns = rows[0]
                            measurements[engine].append(check_ns)
                            writer.writerow((name, source, engine, sample + 1, verdict, parse_ns, check_ns))
                            raw.flush()
                    medians = [statistics.median(measurements[engine]) for engine in engines]
                    summaries.append((name, source, expected, *medians))
                    print(f"{name}: " + ", ".join(f"{e}={t / 1e6:.3f} ms"
                                                  for e, t in zip(engines, medians)), flush=True)
            finally:
                jvm.stdin.close()
        if jvm.returncode != 0:
            raise RuntimeError(f"KATch exited with {jvm.returncode}")
    with (out / "summary.csv").open("w", newline="") as summary:
        writer = csv.writer(summary)
        writer.writerow(("case", "source", "equivalent", *(f"{e}_median_ns" for e in engines)))
        writer.writerows(summaries)


if __name__ == "__main__":
    main()
