"""Verify inputs and observations for the frozen three-round SPP benchmark."""
import argparse
import csv
from collections import Counter
import hashlib
import json
from pathlib import Path

FROZEN = Path(__file__).resolve().parent / "results" / "spp-frozen-384"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(run, frozen):
    lock = json.loads((frozen / "corpus.json").read_text())
    manifest = json.loads((run / "manifest.json").read_text())
    assert manifest["revision"] == lock["katch_revision"]
    assert manifest["rounds"] == lock["rounds"] == 3
    assert manifest["suite"] == "all"
    for flag in ("compare_forward", "compare_backward"):
        assert manifest[flag]
    cases = manifest["cases"]
    columns = ("group", "expected", "sha256")
    assert {name: {k: case[k] for k in columns} for name, case in cases.items()} == lock["cases"]
    assert manifest["orders"] == lock["orders"]
    assert len(cases) == 384
    assert set(manifest["directions"]) == {
        name for name, c in cases.items() if c["group"] in {"point", "guarded-point"}
    }
    if (run / "inputs").is_dir():
        for name, case in cases.items():
            assert digest(run / "inputs" / f"{name}.postfix") == case["sha256"], name

    expected = Counter()
    for round_number, order in enumerate(manifest["orders"]):
        assert len(order) == len(cases) and set(order) == set(cases)
        for name in order:
            engines = ["lean", "katch"]
            if name in manifest["directions"]:
                engines += ["lean-forward", "lean-backward"]
            expected.update((name, engine, round_number) for engine in engines)

    actual = Counter()
    training = Counter()
    positions = {}
    with (run / "observations.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            case = cases[row["case"]]
            assert row["group"] == case["group"]
            assert row["status"] == "ok" and row["verdict"] == str(case["expected"]).lower(), row
            assert int(row["check_ns"]) > 0, row
            if row["phase"] == "training":
                assert row["engine"] == "katch"
                training[row["case"]] += 1
            else:
                assert row["phase"] == "measure"
                key = row["case"], int(row["iteration"])
                actual[row["case"], row["engine"], key[1]] += 1
                positions.setdefault(key, []).append(int(row["position"]))
    assert actual == expected
    assert training == Counter(dict(manifest["training"])), training
    for (name, _), observed in positions.items():
        assert sorted(observed) == list(range(4 if name in manifest["directions"] else 2))
    print(f"Verified 384 cases, {sum(actual.values())} measurements, {sum(training.values())} warmups")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", nargs="?", type=Path, default=FROZEN)
    parser.add_argument("--frozen", type=Path, default=FROZEN)
    args = parser.parse_args()
    audit(args.run, args.frozen)
