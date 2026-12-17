"""Precondition five independent JVMs. Alternate timed engines on the same core."""
import pathlib,os,subprocess,csv,json,random,time,sys
from run import ROOT,digest

def start(jar,out,cpu):
    return subprocess.Popen(['taskset','-c',str(cpu),'java','-Xms256m','-Xmx4g','-Xss10m',
          '-XX:ActiveProcessorCount=1','-cp',str(jar)+os.pathsep+str(out),'BatchKatch'],
          text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=(out/f'jvm{cpu}.stderr').open('w'))

def request(p,path,n):
    p.stdin.write(f'{path}\t{n}\n')
    p.stdin.flush()
    lines=[]
    while True:
        line=p.stdout.readline()
        if not line: raise RuntimeError(f'JVM exited on {path}')
        if line.strip()=='END':break
        lines.append(line.strip())
    assert len(lines)==n
    return lines

def worker(root,jar,out,cpu):
    binary=ROOT/'lean/.lake/build/bin/netkat-dup-free-bench'
    manifest=json.loads((root/'manifest.json').read_text())
    assert digest(binary)==manifest['hashes'][binary.name] and digest(jar)==manifest['hashes'][jar.name]
    cases=manifest['cases']
    order=list(enumerate(cases))
    random.Random(15121+cpu).shuffle(order)
    p=start(jar,out,cpu)
    with (out/f'sustained{cpu}.csv').open('w') as f:
        w=csv.writer(f)
        w.writerow('case block cpu engine position iteration phase verdict parse_ns check_ns batch_wall_ns'.split())
        def batch(c,e,pos,warm,count,training=False):
            path=root/'inputs'/(c['case']+'.postfix')
            assert digest(path)==c['sha256']
            begin=time.monotonic_ns()
            if e=='katch':
                rows=request(p,path,warm+count)
            else:
                rows=subprocess.check_output(['taskset','-c',str(cpu),binary,path,str(warm+count)],text=True).splitlines()
            elapsed=time.monotonic_ns()-begin
            assert len(rows)==warm+count
            for idx,row in enumerate(rows):
                v,parse,check=row.split(',')
                assert v==str(c['expected']).lower() and int(check)>0
                phase='training' if training else 'warmup' if idx<warm else 'measure'
                w.writerow([c['case'],cpu,cpu,e,pos,idx,phase,v,int(parse),int(check),elapsed])
            f.flush()
        for name,n in [('chain-8-eq',2500),('pipeline-3-ne',1000),('grid-4-ne',500),('chain-16-ne',500)]:
            batch(next(c for c in cases if c['case']==name),'katch',-1,n,0,True)
        for i,c in order:
            name=c['case']
            warm,count=(3,5) if 'Cogentco' in name else (8,11) if name.startswith(('chain-128','grid-8','chain-64','grid-6')) else (32,31)
            for pos,engine in enumerate(['lean','katch'][::1 if (cpu+i)%2==0 else -1]):
                batch(c,engine,pos,warm,count)
            print(cpu,name,flush=True)
    p.stdin.close()
    assert p.wait()==0

if __name__=='__main__':
    root,jar,out=map(pathlib.Path,sys.argv[1:4])
    worker(root,jar,out,int(sys.argv[4]))
