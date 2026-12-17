"""Translate routed reachability to shared finite orbit obligations.
This is a semantic cross-check, not a timing of the original NKPL programs.
"""
import collections, csv, gzip, json, pathlib, re, sys, time
from published import atom, seq, union, ZERO, writepair, digest, bench, KATCH_REV, capture

def imports(path):
    return [(path.parent/name).resolve() for name in re.findall('import "(.*?)"',path.open().read(250))]

def routing(topfile,routefile):
    top=topfile.read_text()
    # Verify the complete grammar before interpreting switch/port pairs.
    for a,b in re.findall(r'^N(\d+) = (\d+)',top,re.M): assert a==b
    raw=top.split('top = ')[1].strip()
    edge=r'@pt=(\d+)\?⋅\(@sw←N(\d+)⋅@pt←(\d+)\)'
    assert re.sub(r'@sw=N\d+\?⋅\(E(?:∪E)*\)','S',re.sub(edge,'E',raw)).replace('∪S','')=='@pt=-1?⋅ε∪(S)'
    links=collections.defaultdict(dict)
    for sw,entries in re.findall(r'@sw=N(\d+)\?⋅\((.*?)\)(?=∪@sw|\)$)',raw):
        for port,other,_ in re.findall(edge,entries):
            assert int(port) not in links[int(sw)]
            links[int(sw)][int(port)]=int(other)
    assert sum(map(len,links.values()))==raw.count('@sw←')
    tables={}
    for line in routefile.read_text().strip().splitlines():
        if line=='print @sw=N7': continue
        key,rules=line.split(' = ')
        entry=r'@dst=N(\d+)\?⋅@pt←(-?\d+)'
        assert re.fullmatch(r'S(?:∪S)*',re.sub(r'@sw=N\d+\?⋅\(E(?:∪E)*\)','S',re.sub(entry,'E',rules)))
        table=collections.defaultdict(dict)
        for sw,body in re.findall(r'@sw=N(\d+)\?⋅\(([^()]*)\)',rules):
            sw=int(sw)
            for dst,port in re.findall(entry,body):
                dst,port=int(dst),int(port)
                assert dst not in table[sw]
                table[sw][dst]=sw if port==-1 else links[sw][port]
        tables[key]=dict(table)
    return links,tables

def linear(path):
    groups={}
    for i,line in enumerate(path.read_text().splitlines(),1):
        s=''.join(line.split('--')[0].split())
        if not s or s.startswith(('import','net=')): continue
        if 'check' in s:
            m=re.fullmatch(r'(?:fori∈(\d+)\.\.(\d+)do)?checkexists@pt\(exists@dst\(forward\(@sw=(i|\d+)⋅net\)\)\)≡(\w+)',s)
            assert m,s
            lo,hi,x,key=m.groups()
            for src in range(int(lo),int(hi)+1) if lo else [int(x)]:
                yield i,src,groups[key]
        else:
            k,expr=s.split('=',1)
            def term(a):
                a=a.strip('()')
                if a in groups:return groups[a]
                if a.startswith('rangesum'):
                    lo,hi=map(int,re.fullmatch(r'rangesum@sw(\d+)\.\.(\d+)',a).groups())
                    return set(range(lo,hi+1))
                return {int(re.fullmatch('@sw=(\\d+)',v)[1]) for v in a.split('∪')}
            first,*rest=expr.split('-')
            groups[k]=term(first).difference(*(term(a) for a in rest))

def canonical(table,src,dst):
    order={}
    u=src
    while u is not None and u not in order:
        order[u]=len(order)
        u=table.get(u,{}).get(dst)
    return order,order.get(u,-1)

def route_cases(src,out):
    files=[]
    kinds=collections.Counter()
    required=set()
    def store(path,count,kind):
        files.append(dict(path=str(path.relative_to(src)),sha256=digest(path),kind=kind,checks=count,
            imports={str(p.relative_to(src)):digest(p) for p in imports(path)}))
    def proof(order,back,target=None):
        # No target-dependent pruning. Preserve the entire orbit including a back edge.
        j=order.get(target,len(order)) if target is not None else -1
        key=(len(order),back,j)
        required.add(key)
        return key
    def ident(k):return '_'.join(map(str,k))
    def targets(table,sw,links,reverse):
        # An arbitrary initial destination can also match no rule (zero hops).
        got={sw}
        deps=set()
        starts=({sw}|set(links.get(sw,{}).values())) if reverse else {sw}
        for u in starts:
            for dst in table.get(u,{}):
                order,back=canonical(table,u,dst)
                got.update(order)
                deps.add(proof(order,back))
        return got,' '.join(map(ident,sorted(deps)))
    def naive(path,table,w):
        count=0
        cache={}
        for no,line in enumerate(path.open(),1):
            if not line.startswith('check'): continue
            m=re.fullmatch(r'check\(?@sw=N(\d+)(?:(?:\?⋅|∧)@dst=N(\d+)\)?)?\?⋅\(\(main⋅\(top⋅δ\)\)⋆⋅@sw=N?(\d+)\?\)(≡|≢)∅',''.join(line.split()))
            assert m,line
            sw,dst,end,op=m.groups()
            sw,end=int(sw),int(end)
            if dst is not None:
                order,back=canonical(table,sw,int(dst))
                gates=ident(proof(order,back,end))
                found=end in order
            else:
                if sw not in cache: cache[sw]=targets(table,sw,{},False)
                reached,gates=cache[sw]
                found=end in reached
            assert found==(op=='≢'),(path,no,line,found)
            w.writerow([path.stem,no,sw,dst,end,op,gates])
            count+=1
        return count
    with gzip.open(out/'naive.csv.gz','wt') as f, gzip.open(out/'linear.csv.gz','wt') as g:
        w=csv.writer(f); w.writerow('file line switch dst target assertion obligations'.split())
        z=csv.writer(g); z.writerow('file line switch outputs obligations'.split())
        for path in sorted((src/'nkpl/fig09/linear-reachability').glob('*.nkpl')):
            peer=path.parent.parent/'naive-reachability'/(path.stem+'-reachability.nkpl')
            assert imports(path)==imports(peer),(path,peer)
            links,t=routing(*imports(path))
            table=t['main']
            c=naive(peer,table,w)
            store(peer,c,'naive')
            reverse='net = δ' in path.read_text()
            count=0
            for no,sw,expected in linear(path):
                got,gates=targets(table,sw,links,reverse)
                assert got==expected,(path,no,sw,got^expected)
                z.writerow([path.stem,no,sw,' '.join(map(str,sorted(got))),gates])
                count+=1
            store(path,count,'linear')
            print(path.stem,c,count,len(required),flush=True)
        for path in sorted((src/'nkpl/fig10').glob('*.nkpl')):
            links,t=routing(*imports(path))
            if 'main' in t:
                assert naive(path,t['main'],w)==1
                store(path,1,'reach')
            else:
                ds=[{d for r in t[k].values() for d in r} for k in ['main1','main2']]
                assert ds[0].isdisjoint(ds[1]),path
                store(path,1,'slicing')
                files[-1]['slice_domains']=[sorted(d) for d in ds]
    (out/'sources.json').write_text(json.dumps(files,indent=2))
    for a,b,j in sorted(required):
        name=ident((a,b,j))
        edges=[(i,i+1) for i in range(a-1)]+([(a-1,b)] if b>=0 else [])
        body=union(seq(atom('test',0,i),atom('set',0,k)) for i,k in edges)
        start=atom('test',0,0)
        left=seq(start,('star',body))
        if j<0:
            right=seq(start,union(atom('set',0,k) for k in range(a)))
        else:
            left=seq(left,atom('test',0,j))
            right=ZERO
        n=max(a,j+1)
        yield dict(case=name,expected=j<0 or j>=a,sha256=writepair(out,name,1,n,left,right))

if __name__=='__main__':
    src,out=map(pathlib.Path,sys.argv[1:])
    assert capture(['git','-C',str(src),'rev-parse','HEAD'])==KATCH_REV
    out.mkdir(exist_ok=True)
    cases=list(route_cases(src,out))
    (out/'cases.json').write_text(json.dumps(cases,indent=2))
