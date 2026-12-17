"""Repeat the nondet family without the independent-write certificate."""
import csv
import json
from pathlib import Path
import subprocess
import sys

from run import ROOT, digest


def ablate(folder):
    manifest = json.loads((folder / 'manifest.json').read_text())
    cpu = manifest['cpu']
    exe = ROOT / 'lean/.lake/build/bin/netkat-spp-only'
    driver = ROOT / 'lean/DyNetKAT/BenchmarkSPP.lean'
    variant = driver.with_name('BenchmarkNoFactoring.lean')
    assert variant.read_text() == driver.read_text().replace('SPP.check', 'SPP.compareDD')
    assert digest(driver) == manifest['hashes'][driver.name]
    assert digest(ROOT/'packages/NetKATLean/NetKATLean/Core/SPP.lean') == manifest['hashes']['SPP.lean']
    with (folder / 'unfactored.csv').open('w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['case', 'verdict', 'parse_ns', 'check_ns', 'binary_sha256'])
        sha = digest(exe)
        for i in range(1, 101):
            name = f'nondet-{i}'
            path = folder / 'inputs' / (name + '.postfix')
            case = manifest['cases'][name]
            assert digest(path) == case['sha256']
            result = subprocess.check_output(['taskset', '-c', str(cpu), 'prlimit',
                                              '--as=4294967296', '--', exe, path, '1'], text=True)
            v, p, t = result.strip().split(',')
            assert v == str(case['expected']).lower() and int(t) > 0
            w.writerow([name, v, p, t, sha])
            f.flush()


if __name__ == '__main__':
    ablate(Path(sys.argv[1]))
