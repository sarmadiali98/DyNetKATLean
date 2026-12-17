"""Audit every observation and summarize paired forks without pooling iterations."""
import csv,json,statistics as st,math,sys,pathlib,itertools,collections
from run import digest

def process(root,pattern,info,hot):
    records=collections.defaultdict(list)
    counts=collections.Counter()
    training=collections.Counter()
    cases={c['case']:c for c in info['cases']}
    for path in sorted(root.glob(pattern)):
        for r in csv.DictReader(path.open()):
            name=r['case']
            assert r['verdict']==str(cases[name]['expected']).lower()
            assert int(r['check_ns'])>0 and int(r['parse_ns'])>=0
            counts[r['phase']]+=1
            if r['phase']=='training':
                assert hot and r['engine']=='katch'
                training[int(r['block'])]+=1
                continue
            records[name,int(r['block']),r['engine']].append(r)
    assert len(records)==320 and len(cases)==32, (len(records),len(cases))
    if hot: assert training=={i:4500 for i in range(5)}
    pairs=[]
    for name,c in cases.items():
        if hot:
            warm,n=(3,5) if 'Cogentco' in name else (8,11) if name.startswith(('chain-128','chain-64','grid-8','grid-6')) else (32,31)
        else:
            warm,n=(16,9) if 'Cogentco' in name else (64,21)
        cores=set()
        for b in range(5):
            row=dict(case=name,block=b,regime='sustained' if hot else 'fixed',warm=warm,measure=n)
            positions=set()
            for engine in ['lean','katch']:
                batch=records[name,b,engine]
                assert len(batch)==warm+n
                for j,r in enumerate(batch):
                    assert int(r['iteration'])==j and r['phase']==('warmup' if j<warm else 'measure')
                    assert r['cpu']==batch[0]['cpu'] and r['position']==batch[0]['position']
                positions.add(int(r['position']))
                if engine=='lean':
                    row['cpu']=int(r['cpu'])
                    cores.add(row['cpu'])
                    row['first']='lean' if r['position']=='0' else 'katch'
                else:assert int(r['cpu'])==row['cpu']
                vals=[int(s['check_ns']) for s in batch[warm:]]
                row[engine]=st.median(vals)/1e6
                row[engine+'_parse']=st.median(int(s['parse_ns']) for s in batch[warm:])/1e6
                row[engine+'_tail']=st.median(vals[-(n//2):])/1e6
                row[engine+'_drift']=row[engine+'_tail']*1e6/st.median(vals[:n//2])
                row[engine+'_wall']=int(r['batch_wall_ns' if hot else 'process_wall_ns'])/1e6
            assert positions=={0,1}
            row['ratio']=row['katch']/row['lean']
            row['tail_ratio']=row['katch_tail']/row['lean_tail']
            pairs.append(row)
        assert len(cores)==5
    print(pattern,counts)
    return pairs

def save(path,rows):
    with path.open('w') as f:
        w=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)

def summarize(root,hot,out):
    info=json.loads((root/'manifest.json').read_text())
    for c in info['cases']:
        assert digest(root/'inputs'/(c['case']+'.postfix'))==c['sha256']
    pairs=process(root,'cpu*.csv',info,False)+process(hot,'sustained*.csv',info,True)
    save(out/'paired-blocks.csv',pairs)
    summary=[]
    for c in info['cases']:
        row=dict(case=c['case'],family=c['family'],expected=c['expected'])
        for regime in ('sustained','fixed'):
            rs=[r for r in pairs if r['case']==c['case'] and r['regime']==regime]
            for field in ('lean','katch','ratio','tail_ratio','lean_drift','katch_drift'):
                row[regime+'_'+field]=st.median(x[field] for x in rs)
            row[regime+'_min']=min(x['ratio'] for x in rs)
            row[regime+'_max']=max(x['ratio'] for x in rs)
            row[regime+'_lean_wins']=sum(x['ratio']>1 for x in rs)
        summary.append(row)
    save(out/'cases.csv',summary)
    aggregates=[]
    for family in ['all',*dict.fromkeys(r['family'] for r in summary)]:
        rows=[r for r in summary if family=='all' or r['family']==family]
        rec=dict(family=family,n=len(rows))
        for regime in ('sustained','fixed'):
            ratios=[r[regime+'_ratio'] for r in rows]
            rec[regime+'_wins']=sum(r>1 for r in ratios)
            rec[regime+'_gmean']=st.geometric_mean(ratios)
            rec[regime+'_tail']=st.geometric_mean(r[regime+'_tail_ratio'] for r in rows)
        # Resample whole sustained JVMs, preserving all case correlations.
        percase=[[v['ratio'] for v in pairs if v['case']==r['case'] and v['regime']=='sustained'] for r in rows]
        dist=sorted(st.geometric_mean(st.median(x[j] for j in idx) for x in percase)
                    for idx in itertools.product(range(5),repeat=5))
        rec['bootstrap_low']=dist[int(.025*len(dist))]
        rec['bootstrap_high']=dist[int(.975*len(dist))]
        aggregates.append(rec)
    save(out/'families.csv',aggregates)
    print(aggregates[0])
    chart(summary,out/'ratios.svg')

def chart(rows,path):
    # Log axis and whiskers show the full observed spread, not inferred confidence.
    extent=max(max(abs(math.log2(r['sustained_'+k])) for k in ('min','max')) for r in rows)
    lim=max(2,math.ceil(extent/2)*2)
    def x(r):return 250+(math.log2(r)+lim)*644/(lim+2)
    svg=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1000 1100" width="1000" height="1100">',
        '<rect width="100%" height="100%" fill="white"/><g font-family="DejaVu Sans,sans-serif" fill="#142d46">']
    def label(x,y,t,size=14,anchor='start',w=400):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" font-weight="{w}">{t}</text>')
    label(28,40,'Dup-free equivalence after JVM warmup',25,w=700)
    label(28,68,'KATch time / NetKATLean time   ·   dot = median paired ratio   ·   line = range across five blocks',16)
    label(260,109,'← KATch faster',15,w=700)
    label(890,109,'NetKATLean faster →',15,'end',700)
    for j in range(-lim,3,2):
        u=x(2**j)
        col='#244660' if j==0 else '#d8e2e8'
        svg.append(f'<path d="M{u} 150V1054" stroke="{col}" stroke-width="{2 if not j else 1}"/>')
        label(u,139,(f'1/{2**(-j)}' if j<0 else str(2**j))+'×',13,'middle')
    label(28,139,'Input pair',14,w=700)
    for i,r in enumerate(rows):
        y=167+i*28
        if i and r['family']!=rows[i-1]['family']:svg.append(f'<path d="M28 {y-14}H976" stroke="#b6c7d3"/>')
        a,b,c=[r['sustained_'+k] for k in ('min','ratio','max')]
        col='#116959' if b>1 else '#ae4920'
        label(28,y+5,r['case'])
        svg.append(f'<path d="M{x(a)} {y}H{x(c)}" stroke="{col}" stroke-width="2"/><circle cx="{x(b)}" cy="{y}" r="5.2" fill="{col}"/>')
        label(975,y+5,f'{b:.3g}×',14,'end')
    label(28,1082,'Per-block medians of checker calls. Parsing and JVM startup excluded. Custom corpus only.',14)
    path.write_text('\n'.join(svg+['</g></svg>']))

if __name__=='__main__':
    root,hot,out=map(pathlib.Path,sys.argv[1:])
    out.mkdir(exist_ok=True)
    summarize(root,hot,out)
