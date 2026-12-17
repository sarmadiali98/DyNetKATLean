"""Refresh the no-deadline ledger from atomic per-query records."""
import csv,json,time,sys,os
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parents[2]/'output/unlimited'
cases=json.loads((root/'manifest.json').read_text())['cases']
def update():
    totals=Counter()
    with (root/'results.part').open('w') as f:
        w=csv.writer(f)
        w.writerow(['case','engine','status','expected','actual','check_ns','parse_ns','wall_ns','exit'])
        for c in cases:
            for engine in ['lean','katch']:
                path=root/engine/(c['case']+'.json')
                r=json.loads(path.read_text()) if path.exists() else {'status':'pending'}
                totals[engine,r['status']]+=1
                w.writerow([c['case'],engine,r['status'],c['expected'],*[r.get(k,'') for k in ['verdict','check_ns','parse_ns','wall_ns','code']]])
    (root/'results.part').replace(root/'results.csv')
    ns=[json.loads(p.read_text()) for p in (root/'native').glob('*.json')]
    report=['# Published benchmark rerun','',time.strftime('Updated %Y-%m-%d %H:%M:%S UTC',time.gmtime()),'',
    'One verdict per engine per input, including 300 synthetic cases and 25 point translations. No CPU or elapsed-time deadline. Each Lean invocation has a 4 GiB address-space ceiling and the JVM has a 4 GiB heap ceiling. These are different constraints. KATch is preconditioned with 900 calls. Use this run for validation, not for speed ratios. Pending includes running and queued cases.','',
    '| Engine | Agreed | Mismatches | Errors | Pending |','|---|---:|---:|---:|---:|']
    for e in ['lean','katch']:
        report.append('| '+e+' | '+' | '.join(str(totals[e,k]) for k in ['ok','mismatch','error','pending'])+' |')
    report.extend(['',f'Native KATch passed {sum(r["passed"] for r in ns)} of {len(ns)} completed retries out of 20 formerly timed-out files. The other 576 files passed earlier.','','[Per-case records](results.csv)'])
    (root/'status.part').write_text('\n'.join(report)+'\n')
    (root/'status.part').replace(root/'STATUS.md')
    return not any(totals[e,'pending'] for e in ['lean','katch']) and len(ns)==20
while not update() and '--watch' in sys.argv:
    try:os.kill(int((root/'pid').read_text()),0)
    except ProcessLookupError:break
    time.sleep(15)
