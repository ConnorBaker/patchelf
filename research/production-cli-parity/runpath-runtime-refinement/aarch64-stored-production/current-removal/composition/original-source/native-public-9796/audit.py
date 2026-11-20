"""Measure actual compiler dependencies and match each inherited source and artifact with its donor."""
import argparse,functools,gzip,hashlib,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for name in ('stage','parent','bindings','prod','lean','out'):
    p.add_argument('--'+name,type=Path,required=True)
p.add_argument('--root',action='append',required=True)
a=p.parse_args();a.stage=a.stage.resolve();a.parent=a.parent.resolve();a.prod=a.prod.resolve()
prodlib=a.prod/'.lake/build/lib/lean'
cliproj=a.prod/'.lake/packages/Cli'
roots=[(a.stage,a.stage),(a.parent/'olean',a.parent),(prodlib,a.prod),(cliproj/'.lake/build/lib/lean',cliproj)]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(path) for path,_ in roots))
graph={};donor=json.load(gzip.open(a.bindings))['nodes']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def visit(name):
    if name in graph:return
    for lib,srcdir in roots:
        obj=lib/(name+'.olean')
        if obj.is_file():break
    else:raise ValueError(name)
    src=srcdir/(name+'.lean')
    if not src.is_file() and srcdir==a.parent:
        src=a.prod/(name+'.lean')
    if not src.is_file():raise ValueError(src)
    actual=subprocess.check_output([str(a.lean.resolve()),'--deps',str(src)],text=True,env=env)
    deps=[]
    for line in actual.splitlines():
        dep=Path(line)
        for base,_ in roots:
            if not dep.is_relative_to(base):continue
            local=str(dep.relative_to(base).with_suffix(''));deps.append(local);break
    old=donor.get(name)
    sh,oh=sha(src),sha(obj)
    if old and srcdir!=a.stage:assert (sh,oh)==(old['sha256'],old['artifact']),name
    lines=src.read_text().splitlines()
    graph[name]=dict(source=sh,artifact=oh,dependencies=deps,physical=len(lines),nonblank=sum(bool(l.strip()) for l in lines),owner='local' if srcdir==a.stage else 'Cli' if srcdir==cliproj else 'inherited')
    for dep in deps:visit(dep)
@functools.cache
def closure(name):return {name}.union(*(closure(k) for k in graph[name]['dependencies']))
totals={}
for name in a.root:
    visit(name);c=closure(name);totals[name]={}
    for k,ss in [('all',c),('project',{t for t in c if not t.startswith('Cli')}),('Cli',{t for t in c if t.startswith('Cli')})]:
        totals[name][k]=[len(ss),sum(graph[t]['physical'] for t in ss),sum(graph[t]['nonblank'] for t in ss)]
a.out.write_text(json.dumps(dict(totals=totals,nodes=graph),sort_keys=True,indent=2)+'\n')
print(totals)
