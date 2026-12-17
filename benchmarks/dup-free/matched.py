"""Matched wall-budget coverage screen for all 325 shared published translations."""
import subprocess,sys,time,pathlib,os,csv,json,random,concurrent.futures
from run import ROOT,digest

def worker(cpu,cases,jar,out):
    binary=ROOT/'lean/.lake/build/bin/netkat-dup-free-bench'
    p=None
    def java(path,n):
        nonlocal p
        p.stdin.write(f'{path}\t{n}\n')
        p.stdin.flush()
        rows=[]
        while True:
            line=p.stdout.readline()
            if not line:raise RuntimeError('Java exited')
            if line.strip()=='END':break
            rows.append(line.strip())
        return rows
    with open(out/f'cpu{cpu}.csv','w') as f, concurrent.futures.ThreadPoolExecutor(1) as executor:
        w=csv.writer(f)
        w.writerow('case engine cpu position status completed wall_ns'.split())
        for ix,(folder,c) in enumerate(cases):
            name=c['case']
            path=folder/(name+'.postfix')
            assert digest(path)==c['sha256']
            if p is None:
                p=subprocess.Popen(['taskset','-c',str(cpu),'java','-Xms256m','-Xmx4g','-Xss10m',
                  '-XX:ActiveProcessorCount=1','-cp',str(jar)+os.pathsep+str(out),'BatchKatch'],
                  text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=(out/f'java{cpu}.stderr').open('a'))
                for seed in ('flip-3','inc-3','nondet-3'):
                    pre=java(root/'dnk-extra'/(seed+'.postfix'),300)
                    assert len(pre)==300 and all(v.split(',')[0]==str(seed!='inc-3').lower() for v in pre)
            for pos,e in enumerate(['katch','lean'][::1 if (ix+cpu)%2 else -1]):
                status='ok'
                start=time.monotonic_ns()
                if e=='lean':
                    try:
                        q=subprocess.run(['taskset','-c',str(cpu),'prlimit','--as=12884901888','--',binary,path,'1'],
                                         timeout=3,capture_output=True,text=True)
                        lines=q.stdout.splitlines()
                        if q.returncode:
                            status='error'
                            (out/(name+'.err')).write_text(q.stderr)
                    except subprocess.TimeoutExpired:
                        status='timeout'
                        lines=[]
                else:
                    fut=executor.submit(java,path,1)
                    try:lines=fut.result(timeout=3)
                    except concurrent.futures.TimeoutError:
                        status='timeout'
                        p.kill()
                        p.wait()
                        p=None
                        lines=[]
                wall=time.monotonic_ns()-start
                if status=='ok' and wall>3000000000:status='late'
                if lines:
                    assert len(lines)==1 and lines[0].split(',')[0]==str(c['expected']).lower(), (c,lines)
                    (out/f'{name}-{e}.stdout').write_text(lines[0]+'\n')
                elif status=='ok':raise RuntimeError(name)
                w.writerow([name,e,cpu,pos,status,len(lines),wall]);f.flush()
    if p:
        p.stdin.close()
        assert p.wait()==0

if __name__=='__main__':
    root,jar,out=map(pathlib.Path,sys.argv[1:])
    out.mkdir()
    subprocess.run(['javac','-cp',jar,'-d',out,pathlib.Path(__file__).with_name('BatchKatch.java')],check=True)
    cases=[]
    for d,index in [('dnk-extra','extra'),('dnk-fig11','cases'),('dnk-extra/point','point')]:
        cases.extend((root/d,c) for c in json.loads((root/d/(index+'.json')).read_text()))
    assert len(set(c['case'] for _,c in cases))==325
    random.Random(325).shuffle(cases)
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        for fut in [pool.submit(worker,i,cases[i::6],jar,out) for i in range(6)]:fut.result()
