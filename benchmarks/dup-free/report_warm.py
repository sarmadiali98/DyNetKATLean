"""Render the paper appendix from audited CSVs using ReportLab."""
import csv,math,statistics as st,pathlib,sys,collections
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.lib.utils import simpleSplit
from reportlab.lib.pagesizes import A4

src,dest=map(pathlib.Path,sys.argv[1:])
for key,name in [('R','DejaVuSans'),('B','DejaVuSans-Bold'),('S','DejaVuSerif')]:
    fm.registerFont(TTFont(key,'/usr/share/fonts/truetype/dejavu/'+name+'.ttf'))
def read(s):return list(csv.DictReader((src/s).open()))
rows=read('cases.csv')
agg=read('families.csv')
pairs=read('paired-blocks.csv')
g=agg[0]
ink='#152D43'; muted='#476075'; teal='#046F63'; rust='#A1411D'; light='#CED9E0'; paper='#EDF4F5'
w,h=A4
c=Canvas(str(dest),pagesize=A4,invariant=1)
c.setTitle('NetKATLean and KATch | Dup-free equivalence after warmup')
def text(x,y,s,size=10,font='R',color=ink,align='left'):
    s=str(s)
    c.setFont(font,size);c.setFillColor(HexColor(color))
    width=fm.stringWidth(s,font,size)
    left=x-({'left':0,'center':.5,'right':1}[align]*width)
    assert left>=15 and left+width<w-15 and y<810,(x,y,s)
    c.drawString(left,h-y,s)
def rule(y,x=40,r=555,color=light,stroke=.6):
    c.setStrokeColor(HexColor(color));c.setLineWidth(stroke);c.line(x,h-y,r,h-y)
def para(y,s,x=40,width=515,size=10,lead=15):
    for a in simpleSplit(s,'R',size,width):
        text(x,y,a,size);y+=lead
    return y
def section(y,s):
    text(40,y,s,12,'B',teal)
def header(i,label,title):
    text(40,36,'NETWORK PROGRAMMING     /     DUP-FREE NETKAT',8,'B',teal)
    text(555,36,label.upper(),8,'B',muted,'right')
    rule(48)
    text(40,87,title,21,'S')
    rule(795)
    text(40,808,'NetKATLean    /    KATch c47e741    /    14 December 2026',7.6,'R',muted)
    text(555,808,f'{i}  /  5',8,'B',ink,'right')
def table(y,names,data,xs,pitch=22,size=9):
    for i,(x,s) in enumerate(zip(xs,names)):text(x,y,s,8,'B',muted,'right' if i else 'left')
    rule(y+7)
    for row in data:
        y+=pitch
        for i,(x,s) in enumerate(zip(xs,row)):
            text(x,y,s,size,'R' if i else 'B',ink,'right' if i else 'left')
        rule(y+6)
    return y
def fmt(v):
    a=float(v)
    return f'{a:,.3f}' if a<100 else f'{a:,.1f}'
def ratio(v):return f'{float(v):.3g}×'
def get(name):return next(r for r in rows if r['case']==name)
def rrow(a):
    r=get(a)
    return [a,fmt(r['sustained_lean']),fmt(r['sustained_katch']),ratio(r['sustained_ratio']),ratio(r['fixed_ratio'])]
def close():c.showPage()

header(1,'01   Findings','How JVM warmup changes the comparison')
n=int(g['sustained_wins'])
gm=float(g['sustained_gmean'])
flip=sum((float(r['sustained_ratio'])>1)!=(float(r['fixed_ratio'])>1) for r in rows)
y=para(119,f'After extended JVM training, KATch had the lower paired median time on {32-n} of 32 custom policy pairs. NetKATLean led on {n}. With a separate JVM for each input and a shorter warmup, NetKATLean led on {g["fixed_wins"]}. The ranking changed on {flip} pairs.',size=11,lead=16)
section(y+23,'What the ratio means')
y=para(y+45,f'The geometric mean favors KATch by {1/gm:.2f}×. Each ratio divides KATch checker time by NetKATLean checker time. Values above 1 favor Lean. The sustained comparison uses five JVMs trained on 4,500 calls each. Each timed pair ran on the same core. Both tools agreed with the independent oracle on all inputs.')
y=table(y+23,['Custom family','Pairs','Lean leads','Sustained','Block interval','Short warmup'],
    [[a['family'].capitalize(),a['n'],a['sustained_wins'],ratio(a['sustained_gmean']),
      f"{float(a['bootstrap_low']):.3g} to {float(a['bootstrap_high']):.3g}",ratio(a['fixed_gmean'])] for a in agg],
    [40,182,268,350,460,555],24)
y=para(y+26,'Family values are geometric means of the per-case paired ratios. Intervals resample the five JVM blocks and describe this fixed workload only. Repeated calls are not independent observations.',size=8.7,lead=13)
section(y+23,'Selected equivalent pairs')
y=table(y+45,['Case','Lean ms','KATch ms','Paired ratio','Short ratio'],
    [rrow(k) for k in ['grid-4-eq','grid-6-eq','grid-8-eq','pipeline-4-eq','topology-Cogentco-eq']],
    [40,245,342,450,555],21,8.7)
y=para(y+28,'Times are medians of five within-process medians. Ratios are medians of paired ratios, so dividing the two time columns may give a different number.',size=8.7,lead=13)
section(y+23,'Limits on the claim')
y=para(y+44,'The 32 custom inputs fit the whole-field backend. The published workloads include larger packet domains, where Lean often reaches the run limit. Their results appear separately on pages 3 and 4. This experiment does not establish a general speed advantage for either verifier.')
assert y<795,y
close()

header(2,'02   Custom pairs','Checker times and paired variation')
para(112,'Times are milliseconds. The line spans five observed ratios and the dot marks their median. Each row is one query. “eq” denotes equal policies and “ne” an inequivalent pair.',size=9,lead=13)
lim=max(2,math.ceil(max(abs(math.log2(float(r[k]))) for r in rows for k in ['sustained_min','sustained_max'])/3)*3)
def xpos(v):return 294+(math.log2(float(v))+lim)*205/(lim+2)
for x,v in [(40,'Input'),(207,'Lean'),(265,'KATch'),(554,'Ratio')]:
    text(x,160,v,8,'B',muted,'left' if x==40 else 'right')
text(282,147,'KATch faster',7.3,'B',rust)
text(505,147,'Lean faster',7.3,'B',teal,'right')
for j in range(-lim,3,2):
    x=xpos(2**j)
    text(x,160,str(2**j) if j>=0 else '1/'+str(2**(-j)),6.8,'R',muted,'center')
    c.setLineWidth(.7 if j==0 else .3);c.setStrokeColor(HexColor(muted if j==0 else light))
    c.line(x,h-166,x,h-748)
rule(166)
for i,r in enumerate(rows):
    y=180+i*18
    if i and rows[i-1]['family']!=r['family']:rule(y-11)
    text(40,y,r['case'],8.3)
    for x,k in [(207,'lean'),(265,'katch')]:text(x,y,fmt(r['sustained_'+k]),8.1,'R',ink,'right')
    a,b,d=[float(r['sustained_'+k]) for k in ('min','ratio','max')]
    col=teal if b>1 else rust
    rule(y-3,xpos(a),xpos(d),col,1.3)
    c.setFillColor(HexColor(col));c.circle(xpos(b),h-y+3,2.5,stroke=0,fill=1)
    text(554,y,ratio(b),8,'B',col,'right')
cross=sum(float(r['sustained_min'])<1<float(r['sustained_max']) for r in rows)
para(764,f'The log scale centers on equal time. On {cross} pairs the range crosses 1, so the faster tool varied by block. These lines are observed ranges, not confidence intervals.',size=8.6,lead=12)
close()

header(3,'03   Published workloads','What ran from the KATch artifact')
direct=read('direct.csv')
native=read('native.csv')
extra=read('extended.csv')
def subset(data,**kwargs):
    return [a for a in data if all(a[k]==v for k,v in kwargs.items())]
def completed(rs):return len(subset(rs,status='ok'))
def any_result(rs):return sum(int(a['completed'])>0 for a in rs)
def countrow(title,rs):
    lean=subset(rs,engine='lean');ka=subset(rs,engine='katch')
    return [title,len(lean),completed(lean),completed(ka),any_result(lean),any_result(ka)]
y=para(118,'The artifact calls its three directories fig09, fig10 and fig11. They correspond to Figures 10, 11 and 12 in the paper. Native KATch validation, shared translations and reduced checks answer different questions. None enter the 32-case timing aggregate.')
section(y+19,'Native NKPL assertions')
parts=[('Naive reachability','naive'),('Projected reachability','linear'),('Point queries','reach'),('Slicing','slicing'),('Combinatorial','synthetic')]
data=[]
for title,k in parts:
    rs=subset(native,kind=k)
    data.append([title,len(rs),f"{sum(int(a['checks']) for a in rs):,}",len(subset(rs,status='PASS')),len(subset(rs,status='timeout'))])
y=table(y+41,['Source group','Files','Assertions','Passed files','Timed out'],data,[40,249,334,455,555],19)
y=para(y+25,'KATch ran all 596 selected files under an eight-second watchdog per file. Assertions count the source workload, including loops. A timed-out file may have checked only a prefix. The 33 files in the abbreviated directory are aliases.',size=9,lead=13)
section(y+17,'Shared translations under a 15-second batch limit')
kinds=[('Point queries',subset(direct,suite='point'))]+[(k.title(),[r for r in direct if r['case'].startswith(k+'-')]) for k in ['flip','inc','nondet']]
y=table(y+40,['Family','Pairs','Lean full','KATch full','Lean any','KATch any'],
    [countrow(k,rs) for k,rs in kinds],[40,195,280,373,462,555],20)
y=para(y+26,'Full means all 16 warmups and five measured calls returned. Any means at least one verdict, including warmup. The limit covers the entire process. A timeout is censored data. It does not imply that an individual check took 15 seconds. No incomplete batch enters a median.',size=9.3,lead=13.5)
section(y+17,'Matched single-query coverage')
matched=read('matched.csv')
le=subset(matched,engine='lean');ka=subset(matched,engine='katch')
y=para(y+38,f'Across all 300 synthetic sizes and 25 point queries, Lean completed {completed(le)} of 325 requests within three seconds and KATch completed {completed(ka)}. This includes 264 additional sizes outside the script. The budget covers a new Lean process or a request to a trained JVM. This is a service deadline, not an API speed ratio. The earlier asymmetric probe is excluded.',size=9.5,lead=14)
section(y+16,'History-sensitive queries')
y=para(y+37,'Both tools checked 118 shared routing subqueries and 13 slice-separation conditions. These validate parts of a reduction. Lean did not run the original NKPL histories or execute a million independent naive queries. Seven tutorial examples also agreed.',size=9.5,lead=14)
assert y<795,y
close()

header(4,'04   Interpretation','Why the workloads behave differently')
section(126,'A whole-field table can still be expensive')
y=para(149,'The custom tests use uniform finite domains with at most 256 input packets. Lean branches on whole field values, shares structurally equal nodes and caches operations. It still enumerates inputs. The four-field pipeline has 256 inputs and both query directions favor KATch in all five sustained blocks. This is evidence about the implementations, not an isolated test of any one optimization.')
section(y+20,'Large single-field examples are closer')
y=para(y+43,'In the equivalent 8 by 8 grid query, the source is fixed and the 64 vertices form one field. The negative variant removes one reachable destination. The Cogentco examples use adjacency rather than imported routing tables. Each of the following ranges includes observations on both sides of equal time.')
cases=['grid-8-eq','grid-8-ne','topology-Cogentco-eq','topology-Cogentco-ne']
y=table(y+18,['Input','Lean faster in','Minimum','Median','Maximum'],[[x,get(x)['sustained_lean_wins']+' of 5',*[ratio(get(x)['sustained_'+k]) for k in ('min','ratio','max')]] for x in cases],[40,280,375,462,555],20)
section(y+38,'Routed reachability and the cost of preprocessing')
y=para(y+61,'A hop writes a port before using it, and neither endpoint observes ports. Substituting the physical link into the routing rule preserves endpoint reachability. Recording history does not affect a head-only emptiness test. The 25 point translations retain all switches and either specialize a constant destination or carry it in a second field.')
y=para(y+9,'For the much larger fig09 set, fixing a destination leaves a partial function on switches. The translator follows it from the source and numbers visited switches in order, preserving a cycle if one occurs. Isomorphic path shapes share a check. The translator itself discovers paths. Timing only the resulting formulas would omit substantial work.')
section(y+20,'Why slicing is separate')
y=para(y+43,'Neither policy changes the destination. The two slices accept disjoint destination sets, so a nonempty execution cannot switch slices. The two tools check that separation condition. This argument justifies the source equality but does not make a history comparison into a general dup-free operation.')
assert y<795,y
close()

header(5,'05   Methods','Experimental protocol and evidence')
y=117
def block(title,body):
    global y
    section(y,title)
    y=para(y+21,body,size=9.5,lead=14)+18
block('Execution boundary','One Intel Core i5-8500 host, Lean 4.19.0 and OpenJDK 25.0.5.1. Each JVM had one active processor and a 4 GiB maximum heap. Each pair ran sequentially on one pinned CPU, with alternating engine order. Other jobs ran concurrently. Shared hardware and frequency effects remain possible. Both tools parse identical postfix inputs. API time excludes parsing and process startup.')
block('Two warmup regimes','The initial comparison launched five process pairs per case, discarding 64 calls before 21 measurements, or 16 before nine for Cogentco. Some JVM traces still trended downward. The follow-up trained five long-lived JVMs on the same four corpus inputs before shuffling the full suite. KATch clears operation caches before every parse. JVM compilation and some AST interning can persist. Lean initializes fresh tables and runs a process for each batch.')
block('Sampling and uncertainty','The sustained regime discards 32 calls and measures 31, with 8 and 11 for chains 64/128 and grids 6/8, and 3 and 5 for Cogentco. A finite-relation oracle checks every result. The 95% descriptive interval uses all 3,125 ordered bootstrap resamples of five entire JVM blocks. It cannot establish uncertainty for new inputs, new hosts or different tool versions.')
block('Sensitivity',f'The sustained geometric mean of KATch / Lean times is {gm:.3f}. Using only the last half of each measurement window gives {float(g["sustained_tail"]):.3f}. The shorter regime gives {float(g["fixed_gmean"]):.3f}. The choice of JVM lifecycle changes the conclusion. The sustained protocol was a follow-up and does not establish that every case reached steady state.')
block('Reproduction','WARMED.md describes the exact invocation order, finite domains, translation assumptions and limitations. The evidence archive includes raw iteration and batch measurements, input and source hashes, original-to-reduced query maps, stderr logs and the modified source snapshot. Read cases.csv and paired-blocks.csv for the underlying values.')
section(y,'References')
for label,url in [('Jacobs et al. KATch: A Fast Symbolic Verifier for NetKAT. PLDI 2024. DOI 10.1145/3656454','https://doi.org/10.1145/3656454'),('KATch artifact, commit c47e741. Paper experiment script and NKPL sources.','https://github.com/cornell-netlab/KATch/blob/c47e7419c5b78f48361faeeaadfbe56b430eb224/scripts/paper-exper.sh')]:
    y+=19
    text(40,y,label,9,'R',teal)
    c.linkURL(url,(40,h-y-2,540,h-y+10),relative=0)
assert y<790,y
close()
c.save()
