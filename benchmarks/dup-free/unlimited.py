"""Resumable published checks. No CPU or wall-clock deadline."""
from pathlib import Path
import sys,subprocess,json,csv,time,os,concurrent.futures as cf
from published import fig11
from point import point
from sustained import start, request
from run import digest,ROOT,KATCH_REV,capture
D=Path(__file__).resolve().parent
src=Path(sys.argv[1]).resolve()
jar=next(src.glob('target/scala*/*assembly*.jar'))
out=ROOT/'output'/'unlimited'
out.mkdir(parents=True,exist_ok=True)
binary=ROOT/'lean/.lake/build/bin/netkat-dup-free-bench'
assert capture(['git','-C',str(src),'rev-parse','HEAD'])==KATCH_REV
assert not capture(['git','-C',str(src),'status','--porcelain','--untracked-files=no'])
def write(path,data):
    temp=path.with_suffix('.part')
    temp.write_text(json.dumps(data,indent=2))
    temp.replace(path)
def native():
    work=out/'native'
    work.mkdir(exist_ok=True)
    (work/'results').mkdir(exist_ok=True)
    if not (work/'nkpl').exists():(work/'nkpl').symlink_to(src/'nkpl')
    files=[r for r in csv.DictReader((D/'results/warmed/native.csv').open()) if r['status']=='timeout']
    for r in sorted(files,key=lambda r:(src/r['path']).stat().st_size):
        name=r['path']
        assert digest(src/name)==r['sha256']
        target=work/(name.replace('/','_')+'.json')
        if target.exists():continue
        print('native',name,flush=True)
        begin=time.monotonic_ns()
        with target.with_suffix('.log').open('w') as log:
            code=subprocess.call(['taskset','-c','5','java','-Dunlimited=true','-Xmx4g','-Xss10m','-XX:ActiveProcessorCount=1','-cp',str(jar)+os.pathsep+str(out),'NativeChecks',name],cwd=work,stdout=log,stderr=subprocess.STDOUT)
        passed=not code and 'PASS '+name in target.with_suffix('.log').read_text().splitlines()
        write(target,dict(path=name,passed=passed,code=code,wall_ns=time.monotonic_ns()-begin))
def run(engine,cpu,items):
    p=None
    for c in items:
        name=c['case']
        target=out/engine/(name+'.json')
        if target.exists():continue
        path=out/'inputs'/(name+'.postfix')
        assert digest(path)==c['sha256']
        print(engine,cpu,name,flush=True)
        if engine=='katch' and (not p or p.poll()!=None):
            p=start(jar,out,cpu)
            for seed in ['flip-3','inc-3','nondet-3']:
                pre=request(p,out/'inputs'/(seed+'.postfix'),300)
                assert all(x.split(',')[0]==str(seed!='inc-3').lower() for x in pre)
        begin=time.monotonic_ns()
        code=0
        if engine=='lean':
            q=subprocess.run(['taskset','-c',str(cpu),'prlimit','--as=4294967296','--',binary,path,'1'],capture_output=True,text=True)
            code=q.returncode
            if q.stderr:target.with_suffix('.stderr').write_text(q.stderr)
            lines=q.stdout.splitlines()
        else:
            try:lines=request(p,path,1)
            except RuntimeError:
                code=p.wait()
                lines=[]
        result=dict(case=name,engine=engine,code=code,wall_ns=time.monotonic_ns()-begin,status='error')
        if not code and len(lines)==1:
            v,a,b=lines[0].split(',')
            result.update(verdict=v,parse_ns=int(a),check_ns=int(b),status='ok' if v==str(c['expected']).lower() else 'mismatch')
        write(target,result)
    if p and p.poll()==None:
        p.stdin.close()
        p.wait()
for folder in ['inputs','lean','katch']:(out/folder).mkdir(exist_ok=True)
subprocess.run(['javac','-cp',jar,'-d',out,D/'NativeChecks.java',D/'BatchKatch.java'],check=True)
with cf.ThreadPoolExecutor(6) as pool:
    tasks=[pool.submit(native)]
    cases=list(fig11(src,out/'inputs',True))+list(point(src,out/'inputs'))
    assert len(cases)==325
    write(out/'manifest.json',dict(cases=cases,jar=digest(jar),binary=digest(binary),revision=KATCH_REV))
    def cost(c):
        return (c['values']**c['fields'] if isinstance(c['fields'],int) else c['values']**len(c['fields']),c['case'])
    cases.sort(key=cost)
    tasks.append(pool.submit(run,'katch',4,cases))
    for i in range(4):tasks.append(pool.submit(run,'lean',i,cases[i::4]))
    for future in cf.as_completed(tasks):future.result()
