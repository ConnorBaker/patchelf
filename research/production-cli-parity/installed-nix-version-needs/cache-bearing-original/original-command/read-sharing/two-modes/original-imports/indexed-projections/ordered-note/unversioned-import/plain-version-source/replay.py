"""Verify the complete project graph and build the 18 registered proof/control modules."""
import argparse
import functools
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ap = argparse.ArgumentParser(description=__doc__)
for key in ['repo','sdk']:
    ap.add_argument('--'+key,type=Path,required=True)
for key in ['lib','src']:
    ap.add_argument('--'+key,type=Path,action='append',required=True)
ap.add_argument('--inputs',type=Path,nargs=3,metavar=('CACHED','ORDINARY','FORCED'))
args=ap.parse_args()
here=Path(__file__).resolve().parent
nodes=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
providers=json.loads((here/'providers.json').read_text())
sdk=args.sdk.resolve()/'bin'
def rel(n,ext):
    return Path(*n.split('.')).with_suffix(ext)
@functools.cache
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
with TemporaryDirectory() as tmp:
    d=Path(tmp)
    src=d/'src';src.mkdir()
    prefixes=[d,*map(Path.resolve,args.lib)]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,prefixes)),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    def run(argv,**kw):
        return subprocess.run(argv,cwd=d,env=env,check=True,**kw)
    def facet(n):
        return next(p/rel(n,'.olean') for p in prefixes if (p/rel(n,'.olean')).is_file())
    for f in (here/'source').glob('*.lean'):
        (src/f.name).write_bytes(f.read_bytes())
    for n,(ref,path) in providers.items():
        (src/rel(n,'.lean')).write_bytes(subprocess.check_output(['git','-C',args.repo,'show',ref+':'+path]))
    fresh={f.stem for f in src.glob('*.lean')}
    seen=set()
    def walk(n):
        if n in seen:return
        rec=nodes[n]
        for k,h in rec['direct'].items():
            walk(k)
            assert sha(facet(k))==h,(n,k)
        source=next((f for root in [src,*args.src] if (f:=root/rel(n,'.lean')).is_file() and sha(f)==rec['source']),None)
        assert source,n
        if n in fresh:
            parents=run([sdk/'lean','--deps',source],text=True,capture_output=True).stdout.splitlines()
            direct={}
            for p in map(Path,parents):
                if p.is_relative_to(sdk.parent):continue
                root=next(r for r in prefixes if p.is_relative_to(r))
                k='.'.join(p.relative_to(root).with_suffix('').parts)
                direct[k]=sha(p)
            assert rec['direct']==direct,(n,direct)
            run([sdk/'lean','-DwarningAsError=true','-R',src,'-o',d/rel(n,'.olean'),source])
        assert sha(facet(n))==rec['olean'],(n,'artifact')
        seen.add(n)
    for n in nodes:walk(n)
    for n in ['PlainAdmission','ActualSelectorPair']:run([sdk/'leanchecker',n])
    print(f'{len(seen)} sources and facets, {sum(len(n["direct"]) for n in nodes.values())} project bindings, {len(fresh)} fresh modules')
    if args.inputs:run([sdk/'lean','--run',src/'OriginalCase.lean',*map(Path.resolve,args.inputs)])
