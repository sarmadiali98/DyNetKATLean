"""Build a crosswalk of original sources, translations, and all recorded outcomes."""
import csv,json,pathlib,sys,collections,statistics,hashlib,gzip
from run import digest, KATCH_REV,capture
from analyze_warm import save

def read(path):
    with path.open() as f:return list(csv.DictReader(f))

def main(src,root,out):
    assert capture(['git','-C',str(src),'rev-parse','HEAD'])==KATCH_REV
    native=root/'dnk-native'
    routes=root/'dnk-routes'
    syn=root/'dnk-fig11'
    extra=root/'dnk-extra'
    point=extra/'point'
    out.mkdir(exist_ok=True)
    original=read(native/'status.csv')
    assert len({r['path'] for r in original})==len(original)==596
    for r in original:assert digest(src/r['path'])==r['sha256']
    sources=json.loads((routes/'sources.json').read_text())
    indexed={r['path']:r for r in sources}
    for s in sources:
        assert digest(src/s['path'])==s['sha256']
        for p,h in s['imports'].items():assert digest(src/p)==h
    script=json.loads((syn/'cases.json').read_text())
    for s in script:
        indexed[s['source']]=dict(kind='synthetic',checks=1)
    for r in original:
        record=indexed[r['path']]
        r.update(kind=record['kind'],checks=record['checks'])
    save(out/'native.csv',original)
    aliases=[]
    for folder in ['fig10-less-cogentco','fig11/flip-first11','fig11/inc-first10','fig11/nondet-first15']:
        for a in sorted((src/'nkpl'/folder).glob('*.nkpl')):
            aliases.append(dict(alias=str(a.relative_to(src)),target=str(a.resolve().relative_to(src)),sha256=digest(a)))
    assert len(aliases)==69
    save(out/'aliases.csv',aliases)
    valid=read(routes/'validation.csv')
    assert len(valid)==138
    for r in valid:assert r['expected']==r['lean']==r['katch']
    gates={r['case']:r['lean'] for r in valid}
    for c in json.loads((routes/'obligations.json').read_text()):
        assert digest(routes/(c['case']+'.postfix'))==c['sha256'] and gates[c['case']]==str(c['expected']).lower()
    for name,total in [('naive',1141380+25),('linear',10230)]:
        with gzip.open(routes/(name+'.csv.gz'),'rt') as f:
            count=0
            for r in csv.DictReader(f):
                assert all(k in gates for k in r['obligations'].split())
                count+=1
            assert count==total
    rows=[]
    for family,cs,folder in [('synthetic',script,syn),('point',json.loads((point/'point.json').read_text()),point)]:
        for c in cs:
            p=folder if folder==syn else folder/c['case']
            name=c['case']
            assert digest(p/(name+'.postfix'))==c['sha256']
            runs=[r for r in read(p/'runs.csv') if r['case']==name]
            assert len(runs)==2 and {r['engine'] for r in runs}=={'lean','katch'}
            for r in runs:
                r['suite']=family
                r['source']=c['source']
                raw=(p/(name+'-'+r['engine']+'.stdout')).read_text().splitlines()
                assert r['status']!='mismatch'
                answers=[l.split(',') for l in raw if l.startswith(('true,','false,'))]
                assert len(answers)==int(r['completed'])
                assert all(v==str(c['expected']).lower() for v,_,_ in answers)
                if r['status']=='ok':
                    assert len(answers)==21 and statistics.median(int(v[2]) for v in answers[16:])==int(r['median_check_ns'])
                rows.append(r)
    assert len(rows)==122
    save(out/'direct.csv',rows)
    extended=[r for p in sorted(extra.glob('worker*.csv')) for r in read(p)]
    assert len({(r['case'],r['engine']) for r in extended})==len(extended)==528
    for c in json.loads((extra/'extra.json').read_text()):
        assert digest(extra/(c['case']+'.postfix'))==c['sha256']
        assert digest(src/c['source'])==c['source_sha']
        for e in ('katch','lean'):
            r,=[r for r in extended if r['case']==c['case'] and r['engine']==e]
            r.update(source=c['source'],expected=c['expected'])
            assert r['status']!='mismatch' and (r['status']!='ok' or r['verdict']==str(c['expected']).lower())
    save(out/'extended.csv',sorted(extended,key=lambda r:(r['case'],r['engine'])))
    matchroot=root/'dnk-matched'
    matched=[r for p in sorted(matchroot.glob('cpu*.csv')) for r in read(p)]
    assert len({(r['case'],r['engine']) for r in matched})==len(matched)==650
    index={c['case']:c for c in script+json.loads((extra/'extra.json').read_text())+json.loads((point/'point.json').read_text())}
    for name,c in index.items():
        pair=[r for r in matched if r['case']==name]
        assert len(pair)==2 and {r['engine'] for r in pair}=={'lean','katch'}
        assert len({r['cpu'] for r in pair})==1
        for r in pair:
            r.update(source=c['source'],expected=c['expected'])
            if int(r['completed']):
                response=(matchroot/(name+'-'+r['engine']+'.stdout')).read_text()
                assert response.split(',')[0]==str(c['expected']).lower()
            if r['status']=='ok':
                assert int(r['completed'])==1 and int(r['wall_ns'])<=3000000000
    save(out/'matched.csv',sorted(matched,key=lambda r:(r['case'],r['engine'])))
    print(collections.Counter((r['engine'],r['status']) for r in matched))
    print(collections.Counter((r['kind'],r['status']) for r in original))
    print(collections.Counter((r['suite'],r['engine'],r['status']) for r in rows))
    print(collections.Counter((r['engine'],r['status']) for r in extended))

if __name__=='__main__':main(*map(pathlib.Path,sys.argv[1:]))
