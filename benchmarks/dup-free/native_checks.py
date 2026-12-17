"""Exercise KATch's original interpreter on every paper-selected NKPL file."""
import pathlib,subprocess,sys,csv,os
from run import digest
src,jar,out=(pathlib.Path(x).resolve() for x in sys.argv[1:])
out.mkdir()
(out/'results').mkdir()
(out/'nkpl').symlink_to(src/'nkpl')
java=pathlib.Path(__file__).resolve().with_name('NativeChecks.java')
subprocess.run(['javac','-cp',str(jar),'-d',str(out),str(java)],check=True)
files=[str(p.relative_to(src)) for pattern in ('fig11/*-first*/*','fig10/*',
       'fig09/linear-reachability/*','fig09/naive-reachability/*')
       for p in sorted((src/'nkpl').glob(pattern)) if p.suffix=='.nkpl']
assert len(files)==596
with (out/'status.csv').open('w') as f:
    w=csv.writer(f)
    w.writerow(['path','sha256','status'])
    i=0
    while i<len(files):
        log=out/f'batch-{i}.log'
        with log.open('w') as stream:
            p=subprocess.run(['taskset','-c','5','java','-Xmx4g','-Xss10m','-XX:ActiveProcessorCount=1',
                '-cp',str(jar)+os.pathsep+str(out),'NativeChecks',*files[i:]],cwd=out,stdout=stream,
                stderr=subprocess.STDOUT)
        current=None
        for line in log.read_text().splitlines():
            if line.startswith('BEGIN '):
                current=line[6:]
                assert current==files[i]
            if line.startswith(('PASS ','FAIL ')):
                assert line[5:]==current
                w.writerow([current,digest(src/current),line[:4]])
                i+=1
                current=None
        if current:
            w.writerow([current,digest(src/current),'timeout' if p.returncode==124 else f'error:{p.returncode}'])
            i+=1
        elif p.returncode:
            raise RuntimeError(log)
        f.flush()
