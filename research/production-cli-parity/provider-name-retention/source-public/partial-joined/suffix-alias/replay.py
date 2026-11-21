"""Warm strict replay on the exact ecbf public-provider direct-compiler prefix."""
import argparse, gzip, hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path
q=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
for n in ['repo','sdk','donor']:p.add_argument('--'+n,required=True,type=lambda x:Path(x).resolve())
a=p.parse_args()
prior=json.load(gzip.open(q.parent/'bindings.json.gz'));local=json.loads((q/'bindings.json').read_text())
def path(n):return Path(*n.split('.')).with_suffix('.lean')
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run(args,where,env):
    return subprocess.check_output(args,cwd=where,env=env,stderr=subprocess.STDOUT,text=True)
sys.path.insert(0,str(q.parents[2]/'original-group'));from generate import generate
for n,r in prior.items():
    f=a.donor/path(n);assert sha(f)==r['source'] and sha(f.with_suffix('.olean'))==r['artifact'],n
    for ext,h in r['facets'].items():assert sha(f.with_suffix(ext))==h,(n,ext)
with tempfile.TemporaryDirectory(prefix='filter-alias-') as td:
    d=Path(td);env={**os.environ,'LEAN_PATH':str(d)+os.pathsep+str(a.donor),'PATH':str(a.sdk)+os.pathsep+os.environ['PATH']}
    generate(a.repo,d);shutil.copy(d/'coherent-29',d/'src')
    image=bytearray((d/'src').read_bytes());image[0x6fdc]=0xfd;(d/'aux-29').write_bytes(image)
    for f in q.glob('*.gz'):(d/f.stem).write_bytes(gzip.decompress(f.read_bytes()))
    for n in ['SuffixLaw','RoleConsequence','WrongStage','SuffixPublication']:
        f=path(n);shutil.copy(q/f,d/f);r=local['leaves'][n]
        assert sha(d/f)==r['source'];print(run([a.sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],d,env),end='')
        assert sha((d/f).with_suffix('.olean'))==r['artifact']
        direct={}
        for s in run([a.sdk/'lean','--deps',f],d,env).splitlines():
            root=next((x for x in (a.donor,d) if Path(s).is_relative_to(x)),None)
            if root:direct['.'.join(Path(s).relative_to(root).with_suffix('').parts)]=sha(Path(s))
        assert direct==r['deps'],n
    run([a.sdk/'leanchecker','SuffixPublication'],d,env)
    for n,log in [('Trial','trial.log'),('Compared','compare.log'),('Extra','extra.log'),('Normal','normal.log')]:
        out=run([a.sdk/'lean','-DwarningAsError=true',q/(n+'.lean')],d,env)
        assert out==(q/log).read_text(),n
        print(out,end='')
