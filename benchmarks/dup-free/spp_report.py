"""Audit and report an entire paired sweep. Uses only the standard library."""
from collections import Counter, defaultdict
import csv
import json
import math
from pathlib import Path
import shutil
import statistics
import sys


def read(path):
    with path.open(newline='') as f:
        return list(csv.DictReader(f))


def chart(pairs, out):
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1130" height="440" viewBox="0 0 1130 440">',
           '<rect width="1130" height="440" fill="#fbfcfe"/>',
           '<g font-family="DejaVu Sans, sans-serif" fill="#142e43">',
           '<text x="36" y="38" font-size="23" font-weight="bold">Dup-free equivalence | checker time in milliseconds</text>',
           '<text x="36" y="63" font-size="14">One observation per size. Logarithmic vertical scale. Parsing and process startup excluded.</text>']
    styles = [('lean','#057c80','NetKATLean'), ('katch','#bb5722','KATch'),
              ('raw','#6747a2','SPP without write certificate')]
    for (key, color, label), x in zip(styles,[40,217,350]):
        svg += [f'<path d="M{x} 91h28" stroke="{color}" stroke-width="3"/>',
                f'<text x="{x+36}" y="96" font-size="14">{label}</text>']
    def y(ms):
        return 382 - (math.log10(ms)+3)*35
    for i, family in enumerate(['flip','inc','nondet']):
        left = 83 + i*355
        svg.append(f'<text x="{left}" y="126" font-size="17" font-weight="bold">{family}</text>')
        for exponent in range(-3,5):
            yy = y(10**exponent)
            svg.append(f'<path d="M{left} {yy}h305" stroke="#d6e0e9"/>')
            if i == 0:
                svg.append(f'<text x="{left-10}" y="{yy+4}" text-anchor="end" font-size="12">{10**exponent:g}</text>')
        for size in [1,25,50,75,100]:
            x = left + 305*(size-1)/99
            svg.append(f'<text x="{x}" y="406" text-anchor="middle" font-size="13">{size}</text>')
        for key, color, _ in styles:
            if key == 'raw' and i != 2:
                continue
            pts = []
            for j in range(1,101):
                ms = pairs[f'{family}-{j}'][key]
                assert 0.001 <= ms <= 10000
                pts.append(f'{left+305*(j-1)/99:.1f},{y(ms):.1f}')
            svg.append(f'<polyline stroke="{color}" stroke-width="1.8" fill="none" points="{" ".join(pts)}"/>')
    svg.append('</g></svg>')
    (out/'synthetic.svg').write_text('\n'.join(svg))


def main(folder, out):
    out.mkdir(parents=True, exist_ok=True)
    m = json.loads((folder/'manifest.json').read_text())
    cases = m['cases']
    data = read(folder/'observations.csv')
    extra = read(folder/'unfactored.csv')
    assert len(cases) == len(set(m['order'])) == 357 and len(extra) == 100
    assert Counter(r['case'] for r in data if r['phase']=='training') == dict(m['training'])
    pairs = defaultdict(dict)
    groups = defaultdict(list)
    for r in data:
        name = r['case']
        case = cases[name]
        assert r['status'] == 'ok' and r['verdict'] == str(case['expected']).lower()
        if r['phase'] == 'training':
            continue
        key = r['engine']
        assert key not in pairs[name] and int(r['check_ns']) > 0
        pairs[name][key] = int(r['check_ns'])/1e6
        pairs[name][key+'_parse'] = int(r['parse_ns'])/1e6
    for r in extra:
        name = r['case']
        assert name.startswith('nondet-') and r['verdict'] == 'true' and 'raw' not in pairs[name]
        pairs[name]['raw'] = int(r['check_ns'])/1e6
    assert set(pairs) == set(cases)
    with (out/'pairs.csv').open('w', newline='') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow('case group expected lean_ms katch_ms katch_over_lean lean_parse_ms katch_parse_ms unfactored_ms'.split())
        for name, c in cases.items():
            p = pairs[name]
            group = name.split('-')[0] if c['group']=='synthetic' else c['group']
            groups[group].append(p)
            if group == 'custom':
                groups['custom/'+c['family']].append(p)
            if 'raw' in p:
                groups['nondet/unfactored'].append(dict(p,lean=p['raw']))
            w.writerow([name,group,c['expected'],p['lean'],p['katch'],p['katch']/p['lean'],
                        p['lean_parse'],p['katch_parse'],p.get('raw','')])
    with (out/'summary.csv').open('w',newline='') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow('family n lean_faster lean_median_ms katch_median_ms geomean_katch_over_lean lean_sum_ms katch_sum_ms'.split())
        for name, rows in groups.items():
            a = [p['lean'] for p in rows]
            b = [p['katch'] for p in rows]
            ratios = [y/x for x,y in zip(a,b)]
            w.writerow([name,len(rows),sum(r>1 for r in ratios),
                        *[round(x,6) for x in [statistics.median(a),statistics.median(b),
                          statistics.geometric_mean(ratios),sum(a),sum(b)]]])
    chart(pairs,out)
    for file in ['manifest.json','observations.csv','unfactored.csv']:
        if (folder/file).resolve() != (out/file).resolve():
            shutil.copyfile(folder/file,out/file)


if __name__ == '__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
