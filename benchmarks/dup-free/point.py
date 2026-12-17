"""Figure 10 point queries after eliminating unobserved ports and histories."""
from routed import routing, imports
from published import digest,writepair,atom,seq,union,ZERO
import re,json,pathlib,sys

def point(src,out):
    for path in sorted((src/'nkpl/fig10').glob('*reachability.nkpl')):
        _,tables=routing(*imports(path))
        rules=tables['main']
        line,=[l for l in path.read_text().splitlines() if l.startswith('check')]
        sw,dst,target,sign=re.fullmatch(r'check\(?@sw=N(\d+)(?:(?:\?⋅|∧)@dst=N(\d+)\)?)?\?⋅\(\(main⋅\(top⋅δ\)\)⋆⋅@sw=N?(\d+)\?\)(≡|≢)∅',''.join(line.split())).groups()
        sw,target=int(sw),int(target)
        assert sw!=target
        # Constants are nominal. Compact sparse IDs, retaining a distinct missing target.
        switches=sorted({sw,target,*rules.keys()}|{v for row in rules.values() for v in row.values()})
        ids={s:i for i,s in enumerate(switches)}
        dests=sorted({v for row in rules.values() for v in row})
        did={s:i for i,s in enumerate(dests)}
        def test(s):return atom('test',0,ids[s])
        def write(s):return atom('set',0,ids[s])
        if dst:
            d,n=1,len(ids)
            body=union(seq(test(s),write(row[int(dst)])) for s,row in rules.items() if int(dst) in row)
        else:
            d,n=2,max(len(ids),len(did))
            body=union(seq(test(s),union(seq(atom('test',1,did[x]),write(v)) for x,v in row.items()))
                       for s,row in rules.items())
        left=seq(test(sw),('star',body),test(target))
        name=path.stem
        yield dict(case=name,source=str(path.relative_to(src)),query=line,expected=sign=='≡',
                   fixed_dst=dst,sw=switches,dst=dests,fields=d,values=n,
                   sha256=writepair(out,name,d,n,left,ZERO))
if __name__=='__main__':
    src,out=map(pathlib.Path,sys.argv[1:])
    out.mkdir()
    cases=list(point(src,out))
    assert len(cases)==25
    (out/'point.json').write_text(json.dumps(cases,indent=2,ensure_ascii=False))
