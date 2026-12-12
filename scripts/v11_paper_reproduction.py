#!/usr/bin/env python3
"""Reproduce the pinned v1.1 FatTree driver after its validation gate passes."""

import argparse
from collections import defaultdict
import fcntl
import json
import os
from pathlib import Path
import shutil
from statistics import fmean, median
import subprocess

from v11_benchmark_validation import EVIDENCE, ROOT, live_provenance, timed, verify_reference_source, verdicts
from v11_campaign import GROUPS, digest, queries, write

SCALES = (6, 8, 10, 12, 14, 16)
REPETITIONS = 10
GATE = ROOT / "docs/DYNETIKAT_V11_BENCHMARK_VALIDATION.json"


def matrix():
    for repeat in range(1, REPETITIONS + 1):
        for pods in SCALES:
            for group in GROUPS:
                yield pods, group, repeat


def key(row):
    return row["pods"], row["group"], row["repetition"]


def load_ledger(ledger, configuration, manifest_sha256):
    rows = {}
    if not ledger.exists():
        return rows
    for line in ledger.read_text().splitlines():
        row = json.loads(line)
        identity = key(row)
        if (identity not in configuration or identity in rows
                or row["manifest_sha256"] != manifest_sha256
                or row["input_sha256"] != configuration[identity]["input_sha256"]):
            raise ValueError(f"unexpected, changed or duplicate paper attempt {identity}")
        rows[identity] = row
    return rows


def summarize(rows):
    by_case = defaultdict(list)
    for row in rows:
        by_case[row["pods"], row["group"]].append(row)
    summaries = []
    for (pods, group), case in sorted(by_case.items()):
        successful = [row for row in case if row["status"] == "completed"]
        metrics = {}
        for field in ("wall_seconds", "reported_total_seconds", "reported_preprocessing_seconds",
                      "reported_max_netkat_seconds", "reported_total_minus_preprocessing_seconds"):
            values = [row[field] for row in successful]
            if values:
                metrics[field] = dict(mean=fmean(values), median=median(values),
                                      min=min(values), max=max(values))
        summaries.append(dict(pods=pods, group=group, target=REPETITIONS, attempts=len(case),
                              successes=len(successful), metrics=metrics))
    return summaries


def run_case(folder, path, provenance, group, workers, baseline):
    folder.mkdir()
    source = Path(provenance["paths"]["reference"])
    shutil.copyfile(source / "dnk.py", folder / "dnk.py")
    shutil.copytree(source / "src", folder / "src", ignore=shutil.ignore_patterns("__pycache__"))
    paths = provenance["paths"]
    command = [paths["python"], "-c", provenance["launcher"], folder / "dnk.py", paths["maude"],
               paths["katbv"], path, "-s"]
    if group == "all_properties":
        command.extend(("-t", str(workers)))
    env = dict(os.environ, **provenance["maude_environment"], PYTHONDONTWRITEBYTECODE="1")
    row = timed(command, folder, env, folder / "logs")
    internal = row["reported_seconds"]
    expected = list(queries(path))
    row.update(expected_count=len(expected), workers=workers,
               worker_policy="one_per_property" if group == "all_properties" else "released_cli_default",
               status="failure")
    try:
        row["verdicts"] = verdicts(folder / "logs/stdout", expected, row["exit"], "reference")
        row["actual_count"] = len(row["verdicts"])
        if row["exit"] == 0 and row["verdicts"] == baseline and set(internal) == {"Total", "Preprocessing", "NetKAT"}:
            row.update(status="completed", reported_total_seconds=internal["Total"],
                       reported_preprocessing_seconds=internal["Preprocessing"],
                       reported_max_netkat_seconds=internal["NetKAT"],
                       reported_total_minus_preprocessing_seconds=internal["Total"] - internal["Preprocessing"])
    except ValueError as exc:
        row["diagnostic"] = str(exc)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path, help="external results directory")
    parser.add_argument("--archive", type=Path,
                        default=Path("/home/ali/Downloads/dynetikat-v11/DyNetiKAT-1c6bd42.tar.gz"))
    args = parser.parse_args()
    directory = args.results.resolve()
    if directory == ROOT or ROOT in directory.parents:
        parser.error("results must stay outside the checkout")
    gate = json.loads(GATE.read_text())
    if gate.get("gate") != "PASS" or not all(gate["checks"].values()):
        parser.error("benchmark validation gate has not passed")
    evidence = json.loads(EVIDENCE.read_text())
    provenance = evidence["provenance"]
    source = Path(provenance["paths"]["reference"])
    verify_reference_source(source, args.archive, provenance)
    for name, pin in provenance["binary_sha256"].items():
        if digest(Path(name)) != pin:
            raise ValueError(f"historical runtime binary changed: {name}")
    current = live_provenance(provenance)
    if current != gate["provenance"]:
        raise ValueError("live runtime provenance differs from the audit gate")
    default_workers = int(subprocess.check_output([provenance["paths"]["python"], "-c",
                                                  "import os; print(os.process_cpu_count() or 1)"], text=True))
    baseline = defaultdict(list)
    for row in evidence["queries"]:
        baseline[row["input"]].append(row)
    configurations = {}
    for pods, group, repeat in matrix():
        name = f"fattree_{pods}_pods_{group}.json"
        path = source.parent / "corpus" / name
        checks = baseline[name]
        expected_hash = checks[0]["input_sha256"]
        if digest(path) != expected_hash:
            raise ValueError(f"pinned input changed: {path}")
        configurations[pods, group, repeat] = dict(
            pods=pods, group=group, repetition=repeat, path=str(path), input_sha256=expected_hash,
            workers=len(checks) if group == "all_properties" else default_workers,
            verdicts=[r["reference_verdict"] for r in checks],
        )
    directory.mkdir(parents=True, exist_ok=True)
    lock = (directory / ".lock").open("a")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    manifest = dict(provenance=current, gate_sha256=digest(GATE), timeout_seconds=None,
                    repetitions=REPETITIONS, default_workers=default_workers,
                    runner_sha256=digest(Path(__file__)),
                    harness_sha256=digest(Path(__file__).with_name("v11_benchmark_validation.py")),
                    configurations=list(configurations.values()))
    manifest_path = directory / "manifest.json"
    if manifest_path.exists():
        if json.loads(manifest_path.read_text()) != manifest:
            raise ValueError("existing paper campaign has a different manifest")
    else:
        write(manifest_path, manifest)
    fingerprint = digest(manifest_path)
    ledger = directory / "timings.jsonl"
    rows = load_ledger(ledger, configurations, fingerprint)
    with ledger.open("a", buffering=1) as stream:
        for identity, configuration in configurations.items():
            if identity in rows:
                continue
            pods, group, repeat = identity
            nominal = f"{pods}-{group}-{repeat:02d}"
            folder = directory / nominal
            if folder.exists():
                raise ValueError(f"unrecorded existing attempt requires inspection: {folder}")
            path = Path(configuration["path"])
            if digest(path) != configuration["input_sha256"]:
                raise ValueError(f"input changed before {nominal}: {path}")
            write(directory / "current.json", configuration)
            row = run_case(folder, path, provenance, group,
                           configuration["workers"], configuration["verdicts"])
            if digest(path) != configuration["input_sha256"]:
                row.update(status="failure", diagnostic="input changed during the invocation")
            row.update(pods=pods, group=group, repetition=repeat,
                       input_sha256=configuration["input_sha256"], manifest_sha256=fingerprint,
                       log=str(folder / "logs"))
            stream.write(json.dumps(row, sort_keys=True) + "\n")
            os.fsync(stream.fileno())
            rows[identity] = row
            (directory / "current.json").unlink()
            write(directory / "summary.json", summarize(rows.values()))
            print(f"{len(rows)}/{len(configurations)} {nominal} {row['status']} {row['wall_seconds']:.2f}s",
                  flush=True)
            if row["status"] != "completed":
                raise RuntimeError(f"paper observation failed validation: {folder}")


if __name__ == "__main__":
    main()
