"""Compile the actual additive leaves on a verified, source-pinned and artifact-pinned joined parent."""
import argparse, gzip, hashlib, json, os, shutil, subprocess
from graphlib import TopologicalSorter
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for key in ['lake','mathlib','parent-imports','out']:
    p.add_argument('--'+key, required=True,type=Path)
p.add_argument('--module',action='append',help='Build only this root; defaults to both eager roots and ordinary GNU removal')
args=p.parse_args()
here=Path(__file__).resolve().parent
graph=json.loads(gzip.decompress((here/'sources.json.gz').read_bytes()))
roots=args.module or ['EagerRehomeUseful','EagerRehomeMain','NormalPoolVersions']
out=args.out.resolve();obj=out/'imports';out.mkdir(parents=True,exist_ok=False);obj.mkdir()
env=dict(os.environ,LEAN_PATH=str(obj))
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def run(*opts):
    return subprocess.run([args.lake.resolve(),'env','lean',*opts],env=env,cwd=args.mathlib,text=True,capture_output=True,check=True)
use=set()
def visit(n):
    if n in use:return
    use.add(n)
    for d in graph[n]['deps']:visit(d)
for n in roots:visit(n)
result={}
for n in TopologicalSorter({n:graph[n]['deps'] for n in use}).static_order():
    rec=graph[n];file=here/(n+'.lean');artifact=obj/(n+'.olean')
    if file.exists():
        assert sha(file)==rec['source_sha256'],n
        run('-DwarningAsError=true','-DmaxHeartbeats=200000','-R',here,'-o',artifact,file)
        actual=[Path(k) for k in run('--deps','-R',here,file).stdout.splitlines()]
        deps={k.stem:sha(k) for k in actual if k.parent==obj}
        assert set(deps)==set(rec['deps']),n
        result[n]={'new':True,'imports':deps,'artifact':sha(artifact)}
    else:
        parent=args.parent_imports.resolve()/artifact.name
        assert sha(parent)==rec['artifact_sha256'],n
        artifact.symlink_to(parent)
        result[n]={'new':False,'artifact':rec['artifact_sha256']}
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
