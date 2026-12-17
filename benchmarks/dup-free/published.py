"""Read exactly the NKPL expression subset used by the Figure 11 paper script."""
import csv, json, pathlib, re, statistics, sys, subprocess, time
from run import atom, seq, union, postfix, ONE, ZERO, digest, ROOT, KATCH_REV, capture

def parse(text, env, fields):
    s = ''.join(text.split())
    tokens = re.findall(r'@\w+[≠=←]\d+|\w+|[⋅∪⋆()∅]',s)
    assert ''.join(tokens)==s, s
    it=iter(tokens)
    tok=next(it,None)
    def pop():
        nonlocal tok
        old,tok=tok,next(it,None)
        return old
    def primary():
        a=pop()
        if a=='(':
            t=alt()
            assert pop()==')'
        elif a.startswith('@'):
            f,op,v=re.fullmatch(r'@(\w+)([≠=←])(\d+)',a).groups()
            t=atom({'≠':'not','=':'test','←':'set'}[op],fields.setdefault(f,len(fields)),int(v))
        else:
            t=env[a]
        while tok=='⋆':
            pop()
            t=('star',t)
        return t
    def product():
        terms=[primary()]
        while tok=='⋅':
            pop()
            terms.append(primary())
        return seq(*terms)
    def alt():
        terms=[product()]
        while tok=='∪':
            pop()
            terms.append(product())
        return union(terms)
    t=alt()
    assert tok is None
    return t

def writepair(out,name,d,n,l,r):
    p=out/(name+'.postfix')
    p.write_text(f'{d}\n{n}\n'+' '.join(postfix(l))+'\n'+' '.join(postfix(r))+'\n')
    return digest(p)

def fig11(src,out,full=False):
    for folder in (['flip','inc','nondet'] if full else ['flip-first11','inc-first10','nondet-first15']):
        family=folder.split('-')[0]
        for path in sorted((src/'nkpl/fig11'/folder).glob('*.nkpl')):
            fields={}
            env={'ε':ONE,'∅':ZERO}
            size=int(re.search(r'\d+',path.stem)[0])
            name=f'{family}-{size}'
            for line in path.read_text().splitlines():
                if not line.strip(): continue
                if line.startswith('check '):
                    left,op,right=re.split('([≡≢])',line[6:])
                    l,r=[parse(e,env,fields) for e in [left,right]]
                else:
                    key,body=line.split('=',1)
                    env[key.strip()]=parse(body,env,fields)
            n=dict(flip=3,inc=2,nondet=size+1)[family]
            assert len(fields)==dict(flip=size,inc=size+1,nondet=3)[family]
            assert (op=='≢')==(family=='inc')
            yield dict(case=name,source=str(path.relative_to(src)),target=str(path.resolve().relative_to(src)),
                source_sha=digest(path),fields=fields,values=n,expected=op=='≡',query=line,
                sha256=writepair(out,name,len(fields),n,l,r))

def bench(out,jar,cases,cpu,timeout=15,warm=16,samples=5):
    commands={'lean':[str(ROOT/'lean/.lake/build/bin/netkat-dup-free-bench')],
      'katch':['java','-Xms256m','-Xmx4g','-Xss10m','-XX:ActiveProcessorCount=1','-cp',str(jar),'nkpl.KatchBenchmark']}
    with open(out/'runs.csv','w') as f:
        w=csv.writer(f)
        w.writerow('case engine order status expected completed warmup samples median_check_ns wall_ns'.split())
        for j,c in enumerate(cases):
            name=c['case']
            path=out/(name+'.postfix')
            assert digest(path)==c['sha256']
            for i,e in enumerate(list(commands)[::1 if j%2==0 else -1]):
                cmd=['taskset','-c',str(cpu),'prlimit','--as=12884901888','--',*commands[e],str(path),str(warm+samples)]
                start=time.monotonic_ns()
                try:
                    p=subprocess.run(cmd,capture_output=True,timeout=timeout)
                    stdout,stderr=p.stdout,p.stderr
                    status='ok' if p.returncode==0 else f'error:{p.returncode}'
                except subprocess.TimeoutExpired as ex:
                    stdout,stderr=ex.stdout or b'',ex.stderr or b''
                    status='timeout'
                wall=time.monotonic_ns()-start
                (out/f'{name}-{e}.stdout').write_bytes(stdout)
                (out/f'{name}-{e}.stderr').write_bytes(stderr)
                rows=[line.split(',') for line in stdout.decode().splitlines() if re.fullmatch(r'(?:true|false),\d+,\d+',line)]
                if status=='ok' and len(rows)!=warm+samples: status='incomplete'
                if any(v!=str(c['expected']).lower() for v,_,_ in rows): status='mismatch'
                med=statistics.median(int(t) for _,_,t in rows[warm:]) if status=='ok' else ''
                w.writerow([name,e,i,status,c['expected'],len(rows),warm,samples,med,wall])
                f.flush()
                print(name,e,status,len(rows),flush=True)

if __name__=='__main__':
    src,jar,out=map(pathlib.Path,sys.argv[1:])
    assert capture(['git','-C',str(src),'rev-parse','HEAD'])==KATCH_REV
    out.mkdir()
    cases=list(fig11(src,out))
    assert len(cases)==36
    (out/'cases.json').write_text(json.dumps(cases,indent=2,ensure_ascii=False))
    bench(out,jar,cases,5)
