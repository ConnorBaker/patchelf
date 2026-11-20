"""python3 replay.py REPO FROZEN_PRODUCT CLI_LIBRARY LEAN_SDK WORK [MODULE ...]

Checks every bound source and compiler facet. Rebuilds the requested proof
cone in dependency order, reusing an existing verification workspace only
when all of its recorded source and dependency fingerprints match.
"""
import concurrent.futures as cf
import gzip, hashlib, json, os, pathlib, subprocess, sys
from pathlib import Path
here=Path(__file__).resolve().parent
repo,prod,cli,sdk,work=map(lambda s:Path(s).resolve(),sys.argv[1:6])
graph=json.loads(gzip.decompress((here/'sources.json.gz').read_bytes()))
requested=sys.argv[6:] or ['PhysicalDomain']
needed=set()
def include(n):
    if n in needed:return
    needed.add(n)
    for k in graph[n]['direct']:include(k)
for n in requested:include(n)
src=work/'src';lib=work/'lib';logs=work/'logs';stamps=work/'stamps'
for d in (src,lib,logs,stamps):d.mkdir(parents=True,exist_ok=True)
def sha(data):return hashlib.sha256(data).hexdigest()
def module(n):return Path(*n.split('.'))
def digest(p):return sha(p.read_bytes())
def write(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if not p.exists() or p.read_bytes()!=b:p.write_bytes(b)
env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[lib,prod,cli])),'PATH':str(sdk/'bin')+os.pathsep+os.environ['PATH']}
def run(cmd):
    return subprocess.check_output(cmd,cwd=src,env=env,stderr=subprocess.STDOUT)
proof=set()
for n in needed:
    m=graph[n]; rel=module(n)
    if m['category']=='research':
        p=here/'source'/rel.with_suffix('.lean')
        bs=p.read_bytes() if p.exists() else subprocess.check_output(['git','-C',repo,'cat-file','blob',m['blob']])
        assert sha(bs)==m['sourceSha'],n
        write(src/rel.with_suffix('.lean'),bs);proof.add(n)
    else:
        root=cli if m['category']=='Cli' else prod
        for name,h in m['facets'].items():assert digest(root/rel.parent/name)==h,(n,name)
    for name,h in m['sdk'].items():assert digest(sdk/name)==h,name
    for k,h in m['direct'].items():assert h==graph[k]['facets'][module(k).name+'.olean'],(n,k)
# Place real product facets in the first namespace tree alongside the two
# namespaced research modules. Lean's IR loader selects this first tree.
for n in needed-proof:
    m=graph[n]; rel=module(n)
    root=cli if m['category']=='Cli' else prod
    for name in m['facets']:
        p=lib/rel.parent/name
        p.parent.mkdir(parents=True,exist_ok=True)
        if not p.exists():p.symlink_to(root/rel.parent/name)
def build(n):
    rel=module(n); m=graph[n]
    out=lib/rel.with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
    fingerprint=sha(json.dumps(m,sort_keys=True).encode()); stamp=stamps/n
    if stamp.is_file() and stamp.read_text()==fingerprint and out.exists() and digest(out)==m['facets'][out.name]:
        return
    try:result=run([sdk/'bin/lean','-j1','-DwarningAsError=true','-o',out,rel.with_suffix('.lean')])
    except subprocess.CalledProcessError as e:
        (logs/n).write_bytes(e.output);raise
    assert b'sorryAx' not in result,(n,result)
    (logs/n).write_bytes(result)
    assert digest(out)==m['facets'][out.name],(n,digest(out),m['facets'][out.name])
    stamp.write_text(fingerprint)
done=set()
while done!=proof:
    ready=sorted(n for n in proof-done if set(graph[n]['direct'])&proof<=done)
    assert ready,sorted(proof-done)
    with cf.ThreadPoolExecutor(3) as ex:list(ex.map(build,ready))
    done.update(ready)
for n in requested: print(run([sdk/'bin/leanchecker',n]).decode())
print('PASS',len(proof),'fresh-or-verified research,',len(needed),'project and external modules')
