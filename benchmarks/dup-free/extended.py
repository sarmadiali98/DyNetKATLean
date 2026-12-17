"""Untimed coverage of additional sizes. Each job is claimed by a free CPU."""
import sys,pathlib,json,subprocess,os,time,csv
from published import fig11,ROOT,digest,bench
from sustained import request,start

def prepare(src,out,script):
    out.mkdir()
    cases=list(fig11(src,out,True))
    assert len(cases)==300
    selected={c['case']:c for c in json.loads((script/'cases.json').read_text())}
    for c in cases:
        if c['case'] in selected:
            assert c['source_sha']==selected[c['case']]['source_sha']
            assert c['sha256']==selected[c['case']]['sha256']
    extra=[c for c in cases if c['case'] not in selected]
    assert len(extra)==264
    (out/'extra.json').write_text(json.dumps(extra,indent=2,ensure_ascii=False))
    subprocess.run(['javac','-cp',jar,'-d',out,pathlib.Path(__file__).with_name('BatchKatch.java')],check=True)

def worker(out,cpu):
    # Claim Figure 10 checks on a free core before the extended size probe.
    point=out/'point'
    if point.exists():
        import shutil
        for c in json.loads((point/'point.json').read_text()):
            folder=point/c['case']
            try:folder.mkdir()
            except FileExistsError:continue
            shutil.copy(point/(c['case']+'.postfix'),folder)
            bench(folder,jar,[c],cpu)
    cases=json.loads((out/'extra.json').read_text())
    binary=ROOT/'lean/.lake/build/bin/netkat-dup-free-bench'
    p=None
    with open(out/f'worker{cpu}.csv','w') as f:
        w=csv.writer(f)
        w.writerow('case engine status verdict parse_ns check_ns wall_ns'.split())
        for c in cases:
            name=c['case']
            try: (out/(name+'.lock')).touch(exist_ok=False)
            except FileExistsError:continue
            if p is None:
                p=start(jar,out,cpu)
                for seed in ['flip-3','inc-3','nondet-3']:
                    rows=request(p,out/(seed+'.postfix'),100)
                    assert all(r.split(',')[0]==str(seed!='inc-3').lower() for r in rows)
            path=out/(name+'.postfix')
            assert digest(path)==c['sha256']
            # The extended sweep is a coverage probe, not used for timing ratios.
            for e in ('katch','lean'):
                t=time.monotonic_ns()
                if e=='lean':
                    cmd=['taskset','-c',str(cpu),'prlimit','--cpu=1:1','--as=6442450944','--',binary,path,'1']
                    proc=subprocess.run(cmd,capture_output=True,text=True)
                    status='cpu_limit' if proc.returncode==-9 else f'error:{proc.returncode}' if proc.returncode else 'ok'
                    if proc.stderr:(out/(name+'.stderr')).write_text(proc.stderr)
                    line=proc.stdout.strip() if not proc.returncode else ',,'
                else:
                    line=request(p,path,1)[0]
                    status='ok'
                elapsed=time.monotonic_ns()-t
                v,parse,check=line.split(',')
                if status=='ok' and v!=str(c['expected']).lower():status='mismatch'
                w.writerow([name,e,status,v,parse,check,elapsed])
                f.flush()
            print(name,flush=True)
    if p:
        p.stdin.close()
        assert p.wait()==0

if __name__=='__main__':
    src,jar,out=map(pathlib.Path,sys.argv[1:4])
    if sys.argv[4]=='prepare':prepare(src,out,pathlib.Path(sys.argv[5]))
    else:worker(out,int(sys.argv[4]))
