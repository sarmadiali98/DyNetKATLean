"""Generate an independently checked dup-free corpus and time both APIs."""
import argparse
import csv
import functools
import hashlib
import itertools
import json
import pathlib
import platform
import random
import re
import statistics
import subprocess
import sys
import time
import xml.etree.ElementTree as ET

ROOT = pathlib.Path(__file__).resolve().parents[2]
KATCH_REV = "c47e7419c5b78f48361faeeaadfbe56b430eb224"
ZERO, ONE = ("zero",), ("one",)


def combine(op, terms, empty):
    terms = list(terms)
    if not terms:
        return empty
    while len(terms) > 1:
        terms = [(op, *terms[i:i+2]) if i + 1 < len(terms) else terms[i]
                 for i in range(0, len(terms), 2)]
    return terms[0]


def union(terms):
    return combine("union", terms, ZERO)


def seq(*terms):
    return combine("seq", terms, ONE)


def atom(op, field, value):
    return (op, field, value)


def postfix(term):
    op, *args = term
    if op in {"test", "not", "set"}:
        return [f"{op}:{args[0]}:{args[1]}"]
    return [token for child in args for token in postfix(child)] + [op]


def declared_cases(katch):
    for size in (8, 16, 32, 64, 128):
        edges = [(i, i + 1) for i in range(size - 1)]
        step = edge_policy(edges)
        reaches = seq(atom("test", 0, 0), ("star", step), atom("test", 0, size - 1))
        target = seq(atom("test", 0, 0), atom("set", 0, size - 1))
        yield "chain", str(size), 1, size, reaches, target, ZERO
    for side in (3, 4, 6, 8):
        nodes = list(itertools.product(range(side), repeat=2))
        edges = [(i, j) for i, (x, y) in enumerate(nodes)
                 for j, (u, v) in enumerate(nodes) if abs(x - u) + abs(y - v) == 1]
        yield graph_case("grid", str(side), len(nodes), edges)
    for fields in (1, 2, 3, 4):
        # Independent writes commute. Each stage uses a negated field test.
        stages = [union([atom("test", f, 0),
                         seq(atom("not", f, 0), atom("set", f, 1))])
                  for f in range(fields)]
        yield ("pipeline", str(fields), fields, 4, seq(*stages),
               seq(*reversed(stages)), seq(*stages[1:]))
    for name in ("Mren", "Belnet2003", "Cogentco"):
        path = katch / "nkpl/networks/topologyzoo/src" / f"{name}.graphml"
        graph = ET.parse(path).find("{*}graph")
        ids = sorted(node.attrib["id"] for node in graph.findall("{*}node"))
        indices = {node: i for i, node in enumerate(ids)}
        edges = {(indices[e.attrib["source"]], indices[e.attrib["target"]])
                 for e in graph.findall("{*}edge")}
        edges |= {(b, a) for a, b in edges}
        yield graph_case("topology", name, len(ids), sorted(edges))


def edge_policy(edges):
    return union(seq(atom("test", 0, a), atom("set", 0, b)) for a, b in edges)


def graph_case(family, name, size, edges):
    # Choose the first node incident to a non-loop edge. Topology inputs
    # supply adjacency only. This is undirected reachability, not routing.
    source = min(a for a, b in edges if a != b)
    reached = {source}
    while True:
        expanded = reached | {b for a, b in edges if a in reached}
        if expanded == reached:
            break
        reached = expanded
    ingress = atom("test", 0, source)
    targets = sorted(reached)
    return (family, name, 1, size, seq(ingress, ("star", edge_policy(edges))),
            seq(ingress, union(atom("set", 0, b) for b in targets)),
            seq(ingress, union(atom("set", 0, b) for b in targets[:-1])))


def concrete_oracle(fields, values):
    """Finite relation as rows of output bitsets, with Warshall for star."""
    packets = list(itertools.product(range(values), repeat=fields))
    index = {packet: i for i, packet in enumerate(packets)}
    identity = tuple(1 << i for i in range(len(packets)))

    def image(bits, relation):
        result = 0
        while bits:
            lowest = bits & -bits
            result |= relation[lowest.bit_length() - 1]
            bits ^= lowest
        return result

    @functools.cache
    def evaluate(term):
        op, *args = term
        if op == "zero":
            return (0,) * len(packets)
        if op == "one":
            return identity
        if op in {"test", "not", "set"}:
            f, v = args
            if op == "set":
                return tuple(1 << index[p[:f] + (v,) + p[f+1:]] for p in packets)
            return tuple(bit if (p[f] == v) == (op == "test") else 0
                         for bit, p in zip(identity, packets))
        if op == "star":
            rows = [a | b for a, b in zip(evaluate(args[0]), identity)]
            for i, bit in enumerate(identity):
                for j, row in enumerate(rows):
                    if row & bit:
                        rows[j] = row | rows[i]
            return tuple(rows)
        p, q = map(evaluate, args)
        if op == "union":
            return tuple(a | b for a, b in zip(p, q))
        if op == "seq":
            return tuple(image(a, q) for a in p)
        raise ValueError(op)

    return evaluate


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def make_corpus(directory, katch):
    directory.mkdir()
    cases = []
    for family, name, fields, values, p, equal, different in declared_cases(katch):
        # The same explicit input guard is compiled by both engines.
        domain = seq(*(union(atom("test", f, v) for v in range(values))
                       for f in range(fields)))
        oracle = concrete_oracle(fields, values)
        for expected, q in [(True, equal), (False, different)]:
            base = f"{family}-{name}-{'eq' if expected else 'ne'}"
            path = directory / f"{base}.postfix"
            left, right = seq(domain, p), seq(domain, q)
            a, b = oracle(left), oracle(right)
            if (a == b) != expected:
                raise ValueError(f"{base}: independent oracle rejected declared verdict")
            witness = None
            if not expected:
                row = next(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
                delta = a[row] ^ b[row]
                witness = [row, (delta & -delta).bit_length() - 1]
            lhs, rhs = postfix(left), postfix(right)
            path.write_text(f"{fields}\n{values}\n{' '.join(lhs)}\n{' '.join(rhs)}\n")
            cases.append(dict(case=base, family=family, scale=name, fields=fields,
                              values=values, expected=expected, oracle_witness=witness,
                              tokens=len(lhs) + len(rhs), sha256=digest(path)))
    return cases


def capture(command):
    return subprocess.check_output(command, text=True, stderr=subprocess.STDOUT).strip()


def collect(command, seconds, path):
    start = time.monotonic_ns()
    try:
        p = subprocess.run(command, capture_output=True, timeout=seconds)
        result = (p.stdout, p.stderr, p.returncode, False)
    except subprocess.TimeoutExpired as exc:
        result = (exc.stdout or b"", exc.stderr or b"", None, True)
    elapsed = time.monotonic_ns() - start
    stdout, stderr, status, timeout = result
    path.with_suffix(".stdout").write_bytes(stdout)
    path.with_suffix(".stderr").write_bytes(stderr)
    return stdout.decode(), status, timeout, elapsed


def median(values):
    values = list(values)
    return statistics.median(values) if values else None


def summarize(path):
    directory = path.parent
    plan = json.loads((directory / "manifest.json").read_text())
    with path.open() as file:
        rows = list(csv.DictReader(file))
    out = []
    for case in plan["cases"]:
        for mode in ("cold", "warm"):
            selected = [row for row in rows if row["case"] == case["case"]
                        and row["mode"] == mode]
            if not selected:
                continue
            entry = dict(case, mode=mode)
            for engine in ("lean", "katch"):
                block_times = {}
                block_walls = {}
                statuses = {}
                for row in selected:
                    if row["engine"] != engine:
                        continue
                    block = row["block"]
                    statuses[block] = row["status"]
                    if row["status"] != "ok":
                        continue
                    assert row["verdict"] == str(case["expected"]).lower()
                    if row["phase"] == "measure":
                        block_times.setdefault(block, []).append(int(row["check_ns"]))
                        block_walls[block] = int(row["process_wall_ns"])
                entry[f"{engine}_blocks"] = len(block_times)
                entry[f"{engine}_timeouts"] = list(statuses.values()).count("timeout")
                entry[f"{engine}_errors"] = sum(v not in ("ok", "timeout") for v in statuses.values())
                entry[f"{engine}_median_ns"] = median(map(statistics.median, block_times.values()))
                entry[f"{engine}_wall_ns"] = median(block_walls.values()) if mode == "cold" else None
                if engine == "lean":
                    lean = block_times
                    lean_wall = block_walls
            pairs = sorted(lean.keys() & block_times.keys())
            ratios = [statistics.median(block_times[b]) / statistics.median(lean[b])
                      for b in pairs]
            entry["paired_blocks"] = len(pairs)
            entry["katch_over_lean"] = median(ratios)
            entry["ratio_min"] = min(ratios, default=None)
            entry["ratio_max"] = max(ratios, default=None)
            entry["wall_katch_over_lean"] = (
                median(block_walls[b] / lean_wall[b] for b in pairs) if mode == "cold" else None)
            out.append(entry)
    if not out:
        return
    with (directory / "summary.csv").open("w") as file:
        writer = csv.DictWriter(file, fieldnames=list(out[0]))
        writer.writeheader()
        writer.writerows(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=pathlib.Path)
    parser.add_argument("--katch-source", required=True, type=pathlib.Path)
    parser.add_argument("--jar", required=True, type=pathlib.Path)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--blocks", type=int, default=5)
    parser.add_argument("--warmup", type=int, default=64)
    parser.add_argument("--samples", type=int, default=21)
    parser.add_argument("--timeout", type=float, default=5, help="per process, in seconds")
    parser.add_argument("--warm-timeout", type=float, default=30)
    parser.add_argument("--no-deadline", action="store_true",
                        help="wait for every benchmark process to exit")
    args = parser.parse_args()
    if min(args.blocks, args.warmup, args.samples, args.timeout, args.warm_timeout) <= 0:
        parser.error("counts and timeout must be positive")
    if args.no_deadline:
        args.timeout = args.warm_timeout = None
    katch = args.katch_source.resolve()
    if capture(["git", "-C", str(katch), "rev-parse", "HEAD"]) != KATCH_REV:
        parser.error(f"KATch checkout must be {KATCH_REV}")
    if capture(["git", "-C", str(katch), "status", "--porcelain", "--untracked-files=no"]):
        parser.error("KATch checkout has tracked modifications")
    out = args.output.resolve()
    out.mkdir()
    logs = out / "logs"
    logs.mkdir()
    cases = make_corpus(out / "inputs", katch)
    binary = ROOT / "lean/.lake/build/bin/netkat-dup-free-bench"
    cpu = ["taskset", "-c", str(args.cpu)]
    java = ["java", "-Xms256m", "-Xmx4g", "-Xss10m", "-XX:ActiveProcessorCount=1",
            "-cp", str(args.jar.resolve()), "nkpl.KatchBenchmark"]
    commands = {"lean": cpu + [str(binary)], "katch": cpu + java}
    manifest = vars(args) | dict(
        cases=cases, katch_revision=KATCH_REV, katch_jar_sha256=digest(args.jar),
        lean_binary_sha256=digest(binary), git_revision=capture(["git", "rev-parse", "HEAD"]),
        lean_version=subprocess.check_output(["lake", "--version"], cwd=ROOT / "lean", text=True).strip(),
        java_version=capture(["java", "-version"]), python_version=sys.version,
        platform=platform.platform(), lscpu=capture(["lscpu"]), governor=pathlib.Path(
            f"/sys/devices/system/cpu/cpu{args.cpu}/cpufreq/scaling_governor").read_text().strip(),
        commands=commands, seed=20261207, warm_gate_check_ns=300_000_000,
        sources={str(p.relative_to(ROOT)): digest(p) for p in
                 (pathlib.Path(__file__).resolve(), ROOT / "benchmarks/dup-free/KatchBenchmark.scala",
                  ROOT / "lean/DyNetKAT/BenchmarkDupFree.lean", ROOT / "lean/lake-manifest.json")})
    (out / "manifest.json").write_text(json.dumps(manifest, default=str, indent=2) + "\n")
    rng = random.Random(manifest["seed"])
    eligible = {}
    failed = False
    with (out / "raw.csv").open("w") as file:
        writer = csv.writer(file)
        writer.writerow(("case", "block", "order", "engine", "mode", "phase", "sample",
                         "status", "verdict", "parse_ns", "check_ns", "process_wall_ns", "exit"))
        for mode, blocks in (("gate", [0]), ("cold", range(1, args.blocks + 1)),
                             ("warm", range(1, args.blocks + 1))):
            if failed:
                break
            for block in blocks:
                order = cases.copy()
                rng.shuffle(order)
                for case in order:
                    name = case["case"]
                    if mode == "warm" and len(eligible.get(name, ())) != 2:
                        continue
                    engines = ["lean", "katch"]
                    if (block + cases.index(case)) % 2:
                        engines.reverse()
                    for position, engine in enumerate(engines):
                        warm = mode == "warm"
                        trials = args.warmup + args.samples if warm else 1
                        command = commands[engine] + [str(out / "inputs" / f"{name}.postfix"), str(trials)]
                        if args.no_deadline:
                            print(f"Starting {mode} block {block}: {name} ({engine})", flush=True)
                        stdout, code, timeout, elapsed = collect(
                            command, args.warm_timeout if warm else args.timeout,
                            logs / f"{mode}-{block}-{name}-{engine}")
                        matches = [re.fullmatch(r"(true|false),(\d+),(\d+)", line)
                                   for line in stdout.splitlines()]
                        complete = len(matches) == trials and all(matches)
                        status = "timeout" if timeout else "error" if code or not complete else "ok"
                        expected = str(case["expected"]).lower()
                        if any(m and m[1] != expected for m in matches):
                            status = "mismatch"
                        if mode == "gate" and status == "ok" and int(matches[0][3]) <= manifest["warm_gate_check_ns"]:
                            eligible.setdefault(name, []).append(engine)
                        for i, match in enumerate(matches or [None]):
                            phase = ("gate" if mode == "gate" else "warmup"
                                     if warm and i < args.warmup else "measure")
                            writer.writerow((name, block, position, engine, mode, phase, i, status,
                                             *(match.groups() if match else ("", "", "")), elapsed, code))
                        file.flush()
                        if status != "ok":
                            print(f"{mode} {block} {name} {engine}: {status}", flush=True)
                        if status in ("mismatch", "error"):
                            failed = True
                print(f"Completed {mode} block {block}", flush=True)
                if failed:
                    break
    summarize(out / "raw.csv")
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
