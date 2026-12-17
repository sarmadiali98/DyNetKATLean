"""Paired dup-free SPP sweep. No CPU or elapsed-time deadline."""
import argparse
import csv
import json
from itertools import permutations
import os
from pathlib import Path
import random
import subprocess
import time

from guarded_routes import guarded_routes
from point import point
from published import fig11
from run import KATCH_REV, ROOT, capture, digest, make_corpus
from sustained import start, request

HERE = Path(__file__).resolve().parent
TRAIN = [('chain-8-eq', 300), ('pipeline-3-ne', 300), ('grid-4-ne', 100),
         ('flip-3', 300), ('inc-3', 300), ('nondet-3', 300)]


def sweep(src, out, cpu, rounds=1, compare_forward=False, compare_backward=False, suite="standard"):
    assert rounds >= 1
    assert cpu in os.sched_getaffinity(0)
    jar, = src.glob('target/scala*/*assembly*.jar')
    assert capture(['git', '-C', src, 'rev-parse', 'HEAD']) == KATCH_REV
    assert not capture(['git', '-C', src, 'status', '--porcelain', '--untracked-files=no'])
    binary = ROOT / 'lean/.lake/build/bin/netkat-spp-bench'
    out.mkdir(parents=True)
    inputs = out / 'inputs'
    custom = make_corpus(inputs, src)
    synthetic = list(fig11(src, inputs, True))
    routed = list(point(src, inputs)) if suite != 'guarded-routes' else []
    guarded = list(guarded_routes(inputs)) if suite != 'standard' else []
    cases = {}
    for group, items in [('custom', custom), ('synthetic', synthetic),
                         ('point', routed), ('guarded-point', guarded)]:
        for c in items:
            cases[c['case']] = dict(c, group=group)
    assert len(custom) == 32 and len(synthetic) == 300
    assert not routed or len(routed) == 25
    assert not guarded or len(guarded) == 27
    order = sorted(c['case'] for c in guarded) if suite == 'guarded-routes' else sorted(cases)
    random.Random(15121).shuffle(order)
    orders = [order]
    for round_idx in range(1, rounds):
        shuffled = sorted(order)
        random.Random(15121 + round_idx).shuffle(shuffled)
        orders.append(shuffled)
    subprocess.run(['javac', '-cp', jar, '-d', out, HERE / 'BatchKatch.java'], check=True)
    files = [jar, binary, HERE/'spp.py', HERE/'sustained.py', HERE/'KatchBenchmark.scala',
             HERE/'run.py', HERE/'point.py', HERE/'published.py', HERE/'routed.py',
             HERE/'BatchKatch.java', ROOT/'lean/DyNetKAT/BenchmarkSPP.lean',
             ROOT/'packages/NetKATLean/NetKATLean/Core/SPP.lean',
             ROOT/'packages/NetKATLean/NetKATLean/Core/FieldDD.lean']
    if guarded:
        files.append(HERE/'guarded_routes.py')
    directions = {}
    point_engines = ['lean', 'katch']
    if compare_forward:
        point_engines.append('lean-forward')
    if compare_backward:
        point_engines.append('lean-backward')
        for case in routed + guarded:
            name = case['case']
            directions[name] = capture(['taskset', '-c', str(cpu), binary,
                                        inputs / (name + '.postfix'), '1', '--direction'])
        assert set(directions.values()) <= {'forward', 'backward'}
    engine_orders = list(permutations(point_engines))
    manifest = dict(compare_forward=compare_forward, compare_backward=compare_backward,
                    suite=suite, directions=directions, cases=cases, order=order, orders=orders,
                    rounds=rounds, cpu=cpu, training=TRAIN, revision=KATCH_REV,
                    java=capture(['java', '-version']), host=capture(['lscpu']),
                    lean=capture(['bash','-c','cd lean && lake --version']),
                    hashes={f.name: digest(f) for f in files})
    (out/'manifest.json').write_text(json.dumps(manifest, indent=2))
    jvm = None

    def measure(name, engine, count):
        path = inputs / (name + '.postfix')
        assert digest(path) == cases[name]['sha256']
        begin = time.monotonic_ns()
        if engine == 'katch':
            lines = request(jvm, path, count)
        else:
            direction = {'lean-forward': '--forward', 'lean-backward': '--backward'}.get(engine)
            options = [direction] if direction else []
            result = subprocess.run(['taskset', '-c', str(cpu), 'prlimit', '--as=4294967296',
                                     '--', binary, path, str(count), *options], text=True, capture_output=True)
            if result.stderr:
                (out/(name+'.'+engine+'.stderr')).write_text(result.stderr)
            lines = result.stdout.splitlines() if result.returncode == 0 else []
        wall = time.monotonic_ns() - begin
        expected = str(cases[name]['expected']).lower()
        if len(lines) != count:
            return [('error', '', '', '', wall)]
        data = []
        for line in lines:
            verdict, parse, check = line.split(',')
            status = 'ok' if verdict == expected else 'mismatch'
            data.append((status, verdict, int(parse), int(check), wall))
        return data

    with (out/'observations.csv').open('w', newline='') as stream:
        w = csv.writer(stream)
        w.writerow('case group phase engine position iteration status verdict parse_ns check_ns batch_ns'.split())
        try:
            for round_idx, round_order in enumerate(orders):
                for idx, name in enumerate(round_order):
                    if jvm is None or jvm.poll() is not None:
                        jvm = start(jar, out, cpu)
                        for seed, count in TRAIN:
                            for i, row in enumerate(measure(seed, 'katch', count)):
                                assert row[0] == 'ok'
                                w.writerow([seed,cases[seed]['group'],'training','katch',-1,i,*row])
                        stream.flush()
                    engines = ['lean','katch'] if (idx + round_idx) % 2 == 0 else ['katch','lean']
                    if len(point_engines) > 2 and cases[name]['group'] in ('point', 'guarded-point'):
                        engines = engine_orders[(idx + round_idx) % len(engine_orders)]
                    print(round_idx+1, idx+1, name, flush=True)
                    for pos, engine in enumerate(engines):
                        try:
                            rows = measure(name, engine, 1)
                        except RuntimeError:
                            if engine != 'katch':
                                raise
                            jvm.wait()
                            rows = [('error','','','','')]
                        w.writerow([name,cases[name]['group'],'measure',engine,pos,round_idx,*rows[0]])
                        stream.flush()
        finally:
            if jvm and jvm.poll() is None:
                jvm.stdin.close()
                jvm.wait()
    assert all(digest(f) == manifest['hashes'][f.name] for f in files)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('source', type=Path)
    ap.add_argument('output', type=Path)
    ap.add_argument('cpu', type=int)
    ap.add_argument('--rounds', type=int, default=1)
    ap.add_argument('--compare-forward', action='store_true')
    ap.add_argument('--compare-backward', action='store_true')
    ap.add_argument('--suite', choices=('standard', 'guarded-routes', 'all'), default='standard')
    args = ap.parse_args()
    sweep(args.source.resolve(), args.output.resolve(), args.cpu, args.rounds,
          args.compare_forward, args.compare_backward, args.suite)
