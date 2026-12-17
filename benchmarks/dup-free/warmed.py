"""Paired process blocks for every custom input, without a cold eligibility gate."""
import argparse, csv, json, os, pathlib, random, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from run import ROOT, KATCH_REV, capture, digest, make_corpus

def main():
    ap = argparse.ArgumentParser()
    for key in ['output','source','jar']:
        ap.add_argument(key,type=pathlib.Path)
    a=ap.parse_args()
    out=a.output.resolve()
    out.mkdir()
    src=a.source.resolve()
    assert capture(['git','-C',str(src),'rev-parse','HEAD'])==KATCH_REV
    assert not capture(['git','-C',str(src),'status','--porcelain','--untracked-files=no'])
    cases=make_corpus(out/'inputs',src)
    binary=ROOT/'lean/.lake/build/bin/netkat-dup-free-bench'
    commands={'lean':[str(binary)],'katch':['java','-Xms256m','-Xmx4g','-Xss10m',
        '-XX:ActiveProcessorCount=1','-cp',str(a.jar.resolve()),'nkpl.KatchBenchmark']}
    seed=20261214
    rng=random.Random(seed)
    cpus=sorted(os.sched_getaffinity(0))[:5]
    jobs=[[] for _ in cpus]
    for i,c in enumerate(cases):
        name=c['case']
        # Heavy inputs have multi-second first-phase measurements.
        warm,count=(16,9) if 'Cogentco' in name else (64,21)
        for block in range(5):
            order=list(commands)
            if (i+block)%2: order.reverse()
            jobs[(i+block)%len(cpus)].append((name,block,order,warm,count,str(c['expected']).lower()))
    for queue in jobs: rng.shuffle(queue)
    info=dict(cases=cases,commands=commands,seed=seed,cpus=cpus,jobs=jobs,
        katch=KATCH_REV,head=capture(['git','rev-parse','HEAD']),java=capture(['java','-version']),
        lean=capture(['bash','-c','cd lean && lake --version']),host=capture(['lscpu']),
        os=capture(['uname','-srmo']),python=sys.version,
        hashes={str(p.name):digest(p) for p in [binary,a.jar,pathlib.Path(__file__),
        ROOT/'benchmarks/dup-free/run.py',ROOT/'benchmarks/dup-free/KatchBenchmark.scala',
        ROOT/'lean/DyNetKAT/BenchmarkDupFree.lean',ROOT/'packages/NetKATLean/NetKATLean/Core/FieldDD.lean']})
    (out/'manifest.json').write_text(json.dumps(info,indent=2,default=str))
    def worker(pair):
        cpu,queue=pair
        with open(out/f'cpu{cpu}.csv','w') as f:
            w=csv.writer(f)
            w.writerow('case block cpu engine position iteration phase verdict parse_ns check_ns process_wall_ns'.split())
            for name,block,order,warm,count,expected in queue:
                for pos,engine in enumerate(order):
                    cmd=['taskset','-c',str(cpu),*commands[engine],str(out/'inputs'/f'{name}.postfix'),str(warm+count)]
                    start=time.monotonic_ns()
                    p=subprocess.run(cmd,capture_output=True,text=True)
                    elapsed=time.monotonic_ns()-start
                    (out/f'{name}-{block}-{engine}.stderr').write_text(p.stderr)
                    rows=p.stdout.splitlines()
                    if p.returncode or len(rows)!=warm+count: raise RuntimeError((cmd,p.stderr[-500:]))
                    for i,line in enumerate(rows):
                        v,parse,check=line.split(',')
                        if v!=expected or int(check)<=0: raise ValueError((cmd,i,line))
                        w.writerow([name,block,cpu,engine,pos,i,'warmup' if i<warm else 'measure',v,int(parse),int(check),elapsed])
                    f.flush()
                print(cpu,name,block,flush=True)
    with ThreadPoolExecutor(len(cpus)) as pool:
        list(pool.map(worker,zip(cpus,jobs)))
if __name__=='__main__': main()
