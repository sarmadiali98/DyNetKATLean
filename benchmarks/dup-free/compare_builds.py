"""One fresh process per build and input. Report checker time in nanoseconds."""
import argparse
import csv
import pathlib
import subprocess
import sys

from run import ROOT, digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=pathlib.Path)
    parser.add_argument("baseline", type=pathlib.Path)
    parser.add_argument("jar", type=pathlib.Path)
    parser.add_argument("--candidate", type=pathlib.Path,
                        default=ROOT / "lean/.lake/build/bin/netkat-dup-free-bench")
    parser.add_argument("--groups", nargs="+", default=[
        "chain-8", "grid-3", "pipeline-1", "pipeline-2", "grid-4",
        "chain-16", "pipeline-3", "grid-6"])
    parser.add_argument("--all-cases", action="store_true",
                        help="Also run candidate and KATch outside the selected baseline groups")
    args = parser.parse_args()
    with pathlib.Path(__file__).with_name("results").joinpath("summary.csv").open() as f:
        cases = {row["case"]: row for row in csv.DictReader(f)}
    engines = {
        "baseline": [args.baseline.resolve()],
        "candidate": [args.candidate.resolve()],
        "katch": ["java", "-Xms256m", "-Xmx4g", "-Xss10m",
                  "-XX:ActiveProcessorCount=1", "-cp", args.jar, "nkpl.KatchBenchmark"],
    }
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["case", "expected", *[f"{e}_ns" for e in engines]])
    groups = list(dict.fromkeys(name.rsplit("-", 1)[0] for name in cases))
    for group in (groups if args.all_cases else args.groups):
        for suffix in ("eq", "ne"):
            name = f"{group}-{suffix}"
            case = cases[name]
            path = args.inputs / f"{name}.postfix"
            if digest(path) != case["sha256"]:
                raise ValueError(f"Input differs from the checked corpus: {path}")
            expected = case["expected"].lower()
            times = []
            for engine, command in engines.items():
                if engine == "baseline" and group not in args.groups:
                    times.append("")
                    continue
                raw = subprocess.check_output([*command, path, "1"], text=True)
                verdict, _, elapsed = raw.strip().split(",")
                if verdict != expected:
                    raise ValueError(f"{engine} returned {verdict} for {name}, expected {expected}")
                times.append(int(elapsed))
            out.writerow([name, expected, *times])
            sys.stdout.flush()


if __name__ == "__main__":
    main()
