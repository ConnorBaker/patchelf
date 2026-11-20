"""Census a replay directory by compiler-selected imports, including public meta imports."""
import concurrent.futures as futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

stage, prod, sdk, output = (Path(x).resolve() for x in sys.argv[1:])
obj = stage/'olean'
lib = prod/'lean/.lake/build/lib/lean'
cli = prod/'lean/.lake/packages/Cli'
clilib = cli/'.lake/build/lib/lean'
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(obj,clilib))))
sources = {}
for base,name in [(prod/'lean','production'), (cli,'Cli'), (stage,'research')]:
    for file in base.rglob('*.lean'):
        rel = file.relative_to(base)
        if any(x.startswith('.') for x in rel.parts): continue
        m=rel.with_suffix('').as_posix()
        if (obj/(m+'.olean')).exists() or (clilib/(m+'.olean')).exists():
            sources[m]=(file,name)
roots=['FreshCommand','StoredSonameCommand','StoredSonameIdentity','Public']
four_roots=roots.copy()
roots += ['NeededAction','RemovalAction']
six_roots=roots.copy()
roots += ["PublicNeeded","MainNeeded"]
nodes={}
def record(m):
    file,name=sources[m]
    data = subprocess.check_output([sdk/'bin/lean','--deps',file],cwd=stage,env=env,text=True)
    deps=[]
    for path in map(Path,data.splitlines()):
        if path.is_relative_to(sdk):continue
        for base in [obj,lib,clilib]:
            if path.is_relative_to(base):
                deps.append(path.relative_to(base).with_suffix('').as_posix())
                break
        else: raise RuntimeError(path)
    artifact=(clilib if name=='Cli' else obj)/(m+'.olean')
    return dict(owner=name,sha256=sha(file),artifact=sha(artifact),
                physical=len(file.read_bytes().splitlines()),nonblank=sum(bool(x.strip()) for x in file.read_bytes().splitlines()),deps=deps)
def closure(m):
    return {m}.union(*(closure(k) for k in nodes[m]['deps']))
import functools
closure=functools.cache(closure)
nexts=set(roots)
with futures.ThreadPoolExecutor(max_workers=4) as pool:
    while nexts:
        tasks=sorted(nexts)
        nodes.update(zip(tasks,pool.map(record,tasks)))
        nexts={i for m in tasks for i in nodes[m]['deps']}-nodes.keys()
def total(roots):
    cone=set().union(*(closure(m) for m in roots))
    return {n:[len(xs),sum(nodes[m]['physical'] for m in xs),sum(nodes[m]['nonblank'] for m in xs)]
            for n in ['research','production','Cli'] for xs in [[m for m in cone if nodes[m]['owner']==n]]}
report=dict(roots={m:total([m]) for m in roots},four_root_union=total(four_roots),four_root_bindings=sum(len(closure(m))-1 for m in set().union(*(closure(m) for m in four_roots))),six_root_union=total(six_roots),six_root_bindings=sum(len(closure(m))-1 for m in set().union(*(closure(m) for m in six_roots))),union=total(roots),transitive_bindings=sum(len(closure(m))-1 for m in nodes),nodes=nodes)
output.write_bytes(gzip.compress(json.dumps(report,sort_keys=True).encode(),mtime=0))
print(json.dumps({k:v for k,v in report.items() if k!='nodes'},indent=2))
