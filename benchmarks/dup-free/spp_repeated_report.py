"""Validate paired sweep observations and summarize per-case checker times."""
import argparse
from collections import defaultdict
import csv
import json
from pathlib import Path
from statistics import median


def summarize(directory):
    manifest = json.loads((directory / 'manifest.json').read_text())
    samples = defaultdict(dict)
    warmups = 0
    with (directory / 'observations.csv').open(newline='') as source:
        for row in csv.DictReader(source):
            if row['phase'] == 'training':
                assert row['engine'] == 'katch' and row['status'] == 'ok', row
                warmups += 1
                continue
            case = manifest['cases'][row['case']]
            key = (row['case'], row['engine'])
            round_index = int(row['iteration'])
            assert row['status'] == 'ok' and row['verdict'] == str(case['expected']).lower(), row
            assert round_index not in samples[key], row
            samples[key][round_index] = int(row['check_ns'])
    rounds = manifest['rounds']
    assert warmups >= sum(count for _, count in manifest['training'])
    extra_engines = [
        f'lean-{direction}' for direction in ('forward', 'backward')
        if manifest.get(f'compare_{direction}', False)
    ]
    engines = ['lean', 'katch', *extra_engines]
    has_directions = bool(manifest.get('directions'))
    measured = set(manifest['order'])
    point_groups = {'point', 'guarded-point'}
    points = sum(manifest['cases'][name]['group'] in point_groups for name in measured)
    assert len(samples) == 2 * len(measured) + points * len(extra_engines)
    with (directory / 'summary.csv').open('w', newline='') as destination:
        writer = csv.writer(destination)
        writer.writerow(['case', 'group', 'rounds', *(['direction'] if has_directions else []), *(
            f'{engine}_{stat}_ms' for engine in engines for stat in ('median', 'min', 'max'))])
        for name, case in manifest['cases'].items():
            if name not in measured:
                continue
            row = [name, case['group'], rounds]
            if has_directions:
                row.append(manifest['directions'].get(name, ''))
            for engine in engines:
                if engine in extra_engines and case['group'] not in point_groups:
                    row.extend(('', '', ''))
                    continue
                values = samples[name, engine]
                assert set(values) == set(range(rounds)), (name, engine, values)
                times = [value / 1e6 for value in values.values()]
                row.extend((median(times), min(times), max(times)))
            writer.writerow(row)
    print(f"Verified {len(samples) * rounds} measurements across {rounds} rounds, {warmups} warmup observations")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    summarize(parser.parse_args().directory)
