import csv
import importlib.util
import json
import subprocess
import sys
from pathlib import Path

root, old, new = map(Path, sys.argv[1:])
spec = importlib.util.spec_from_file_location("full_bench", "benchmarks/full/run.py")
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
names = ["upstream-cycle-delete-dup", "upstream-e4-vs-e5", "upstream-e4-vs-e6",
         "upstream-small-commute-after-star"]
manifest = json.loads((root / "replay/manifest.json").read_text())
expected = {row["case"]: row["expected"] for row in manifest["workload"]}
engines = [("early-mismatch", old), ("shared-control-edges", new)]
with (root / "targeted.csv").open("w", newline="") as out:
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["batch", "case", "sample", "order", "engine", "verdict", "parse_ns", "check_ns"])
    for batch in range(6):
        for sample in range(7):
            offset = (batch + sample) % len(names)
            for case in names[offset:] + names[:offset]:
                path = root / "replay/inputs" / f"{case}.postfix"
                order = engines if (batch + sample + names.index(case)) % 2 == 0 else engines[::-1]
                for position, (engine, binary) in enumerate(order, 1):
                    text = subprocess.check_output(["taskset", "-c", "4", binary, "regions", path, "1"], text=True)
                    verdict, parse_ns, check_ns = runner.parse_rows(text.splitlines(), 1, expected[case])[0]
                    writer.writerow([batch + 1, case, sample + 1, position, engine, verdict, parse_ns, check_ns])
