"""Validate the shared orbit subqueries, slice separation, and tutorial examples."""
import sys,json,csv,subprocess,pathlib,re,gzip
from published import parse,writepair,atom,seq,union,ONE,ZERO,ROOT,digest
from sustained import start,request

def obligations(src,out):
    yield from json.loads((out/'cases.json').read_text())
    sources=json.loads((out/'sources.json').read_text())
    for c in sources:
        if c['kind']!='slicing':continue
        # Partition dst by its membership pattern. Tests only, no field mutations.
        a,b=map(set,c['slice_domains'])
        classes=sorted({(i in a,i in b) for i in a|b}|{(False,False)})
        guards=[union(atom('test',0,i) for i,pair in enumerate(classes) if pair[j]) for j in (0,1)]
        name=pathlib.Path(c['path']).stem
        yield dict(case=name,source=c['path'],classes=classes,expected=True,
            sha256=writepair(out,name,1,len(classes),seq(*guards),ZERO))
    path=src/'nkpl/tutorial.nkpl'
    for i,line in enumerate(path.read_text().splitlines(),1):
        if not line.startswith('check ') or 'δ' in line: continue
        # Relabel only constants. Preserve one extra representative for all other values.
        values={}
        expr=re.sub(r'(?<=[=←≠])\d+',lambda m:str(values.setdefault(m[0],len(values))),line[6:])
        left,op,right=re.split('([≡≢])',expr)
        fields={}
        env={'⊥':ZERO,'⊤':ONE,'ε':ONE,'∅':ZERO}
        l,r=[parse(e.replace('⊥','∅').replace('⊤','ε'),env,fields) for e in (left,right)]
        name=f'tutorial-{i}'
        yield dict(case=name,source_sha=digest(path),line=line,expected=op=='≡',fields=fields,values=values,
            sha256=writepair(out,name,max(1,len(fields)),len(values)+1,l,r))

def main():
    src,jar,out=map(pathlib.Path,sys.argv[1:])
    cases=list(obligations(src,out))
    (out/'obligations.json').write_text(json.dumps(cases,indent=2,ensure_ascii=False))
    subprocess.run(['javac','-cp',jar,'-d',out,pathlib.Path(__file__).with_name('BatchKatch.java')],check=True)
    p=start(jar,out,5)
    binary=ROOT/'lean/.lake/build/bin/netkat-dup-free-bench'
    with (out/'validation.csv').open('w') as f:
        w=csv.writer(f)
        w.writerow(['case','expected','lean','katch'])
        for c in cases:
            path=out/(c['case']+'.postfix')
            assert digest(path)==c['sha256']
            lean=subprocess.check_output(['taskset','-c','5',binary,path,'1'],text=True).split(',')[0]
            katch=request(p,path,1)[0].split(',')[0]
            expected=str(c['expected']).lower()
            w.writerow([c['case'],expected,lean,katch])
            f.flush()
            if lean!=expected or katch!=expected: raise ValueError(c)
    p.stdin.close()
    assert p.wait()==0
    keys={c['case'] for c in cases}
    for table in ['naive','linear']:
        with gzip.open(out/(table+'.csv.gz'),'rt') as f:
            for row in csv.DictReader(f):
                assert set(row['obligations'].split())<=keys
    print('validated',len(cases))

if __name__=='__main__':main()
