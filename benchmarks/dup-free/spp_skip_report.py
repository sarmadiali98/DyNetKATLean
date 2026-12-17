"""Audit paired sweeps and summarize field skipping and default compression."""
import csv
import json
from collections import Counter, defaultdict
from pathlib import Path
import shutil
import statistics as stats
import sys

from run import digest

PRIOR = Path(__file__).resolve().parent / 'results/spp'


def load(path):
    with path.open(newline='') as f:
        return list(csv.DictReader(f))


def draw_scaling(rows, output):
    """Plot individual observations on the same scale in both panels."""
    import math

    points = {row['case']: row for row in rows}
    series = [('old_lean_ms', 'Previous Lean', '#747f8c'),
              ('lean_ms', 'Field skipping + compression', '#006e68'),
              ('katch_ms', 'Warmed KATch', '#bd4b1a')]
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 475" width="1080" height="475">',
           '<title>Flip and Increment checker timings by benchmark size</title>',
           '<rect width="1080" height="475" fill="#fbfcfd"/>',
           '<g fill="#173348" font-family="DejaVu Sans, sans-serif">',
           '<text x="36" y="40" font-size="23" font-weight="bold">Checker time by input size</text>',
           '<text x="36" y="64" font-size="14">Milliseconds on a logarithmic scale. One observation per input, excluding parsing and startup.</text>']
    for x, (_, label, color) in zip([38,222,507], series):
        svg.append(f'<path d="M{x} 95h26" stroke="{color}" stroke-width="3"/>')
        svg.append(f'<text x="{x+35}" y="100" font-size="14">{label}</text>')
    for left, family, title in [(92,'flip','Flip'), (597,'inc','Increment')]:
        svg.append(f'<text x="{left}" y="140" font-size="18" font-weight="bold">{title}</text>')
        for power in range(-2,5):
            y = 410 - (power+2)*41
            svg.append(f'<path d="M{left} {y}h428" stroke="#d8e0e7"/>')
            svg.append(f'<text x="{left-9}" y="{y+4}" text-anchor="end" font-size="12">{10**power:g}</text>')
        for i in [1,25,50,75,100]:
            x = left + (i-1)*428/99
            svg.append(f'<text x="{x:.2f}" y="434" font-size="13" text-anchor="middle">{i}</text>')
        for key, label, color in series:
            coords = []
            for i in range(1,101):
                t = points[f'{family}-{i}'][key]
                y = 410 - (math.log10(t)+2)*41
                x = left + (i-1)*428/99
                coords.append(f'{x:.2f},{y:.2f}')
            svg.append(f'<polyline points="{" ".join(coords)}" stroke="{color}" stroke-width="1.9" fill="none"/>')
    svg.append('</g></svg>')
    output.write_text('\n'.join(svg) + '\n')


def report(folder, out):
    prior = json.loads((PRIOR/'manifest.json').read_text())
    run = json.loads((folder/'manifest.json').read_text())
    for k in ['cases', 'order', 'training', 'revision']:
        assert prior[k] == run[k], k
    for name in ['spp.py', 'sustained.py', 'BatchKatch.java', 'KatchBenchmark.scala',
                 'BenchmarkSPP.lean', 'FieldDD.lean']:
        assert prior['hashes'][name] == run['hashes'][name], name
    assert digest(PRIOR/'SPP.lean.txt') == prior['hashes']['SPP.lean']
    cases = run['cases']
    old = {r['case']: r for r in load(PRIOR/'pairs.csv')}
    assert set(old) == set(cases) == set(run['order']) and len(old) == 357
    observations = load(folder/'observations.csv')
    training = [r for r in observations if r['phase']=='training']
    assert Counter(r['case'] for r in training) == dict(run['training'])
    assert observations[:len(training)] == training
    measured = observations[len(training):]
    assert len(measured) == 714
    for r in observations:
        c = cases[r['case']]
        assert r['status']=='ok' and r['verdict']==str(c['expected']).lower()
        assert int(r['check_ns']) > 0 and int(r['parse_ns']) >= 0

    rows = []
    groups = defaultdict(list)
    for idx, name in enumerate(run['order']):
        if (folder/'inputs').exists():
            assert digest(folder/'inputs'/(name+'.postfix')) == cases[name]['sha256']
        pair = measured[idx*2:idx*2+2]
        engines = ['lean','katch'] if idx%2==0 else ['katch','lean']
        for pos, r in enumerate(pair):
            assert (r['phase'],r['case'],r['engine'],int(r['position'])) == (
                'measure',name,engines[pos],pos)
        l, j = sorted(pair, key=lambda r: r['engine']=='katch')
        prev = float(old[name]['lean_ms'])
        lean, katch = (int(r['check_ns'])/1e6 for r in (l,j))
        family = old[name]['group']
        row = dict(case=name,family=family,verdict=l['verdict'],old_lean_ms=prev,
                   lean_ms=lean,katch_ms=katch,old_over_new=prev/lean,katch_over_lean=katch/lean,
                   lean_parse_ms=int(l['parse_ns'])/1e6,katch_parse_ms=int(j['parse_ns'])/1e6)
        rows.append(row)
        groups[family].append(row)
        if family == 'custom':
            groups['custom/'+cases[name]['family']].append(row)

    out.mkdir(parents=True,exist_ok=True)
    draw_scaling(rows,out/"scaling.svg")
    for f in ['manifest.json','observations.csv']:
        if (folder/f).resolve() != (out/f).resolve():
            shutil.copyfile(folder/f,out/f)
    with (out/'pairs.csv').open('w',newline='') as f:
        w = csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(sorted(rows,key=lambda r:r['case']))
    with (out/'summary.csv').open('w',newline='') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow('family n improved lean_faster old_median_ms lean_median_ms katch_median_ms old_over_new_gmean katch_over_lean_gmean old_total_ms lean_total_ms katch_total_ms'.split())
        for group in ['custom','flip','inc','nondet','point',*sorted(g for g in groups if '/' in g)]:
            batch = groups[group]
            times = [[r[k] for r in batch] for k in ('old_lean_ms','lean_ms','katch_ms')]
            ratios = [[r[k] for r in batch] for k in ('old_over_new','katch_over_lean')]
            w.writerow([group,len(batch),*[sum(v>1 for v in a) for a in ratios],
                        *[round(stats.median(a),6) for a in times],
                        *[round(stats.geometric_mean(a),6) for a in ratios],
                        *[round(sum(a),6) for a in times]])


if __name__ == '__main__':
    report(Path(sys.argv[1]),Path(sys.argv[2]))
