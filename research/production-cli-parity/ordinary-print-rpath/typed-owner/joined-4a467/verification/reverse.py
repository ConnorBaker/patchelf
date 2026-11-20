"""Rebind the archived 6ee92e90 publication proof to a corrected native build."""
from pathlib import Path
import argparse,concurrent.futures,functools,gzip,hashlib,json,os,shutil,subprocess
p=argparse.ArgumentParser(description=__doc__)
for k in ['sdk','parent-stage','baseline','product','stage']:
    p.add_argument('--'+k,type=lambda f:Path(f).resolve(),required=True)
a=p.parse_args();src=a.stage/'src';obj=a.stage/'olean';logs=a.stage/'logs'
for out in (src,obj,logs):out.mkdir(exist_ok=True,parents=True)
assert not list(obj.rglob('*.olean')), 'use an empty output stage'
shutil.copyfile(Path(__file__).parent/'NativeValidation.lean',src/'NativeValidation.lean')
base=json.loads(gzip.decompress(a.baseline.read_bytes()))['nodes']
sdk=a.sdk;env=os.environ|{'LEAN_PATH':str(obj),'PATH':str(sdk/'bin')+os.pathsep+os.environ['PATH']}
exts=['.olean','.ir','.olean.private','.olean.server']
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def facets(l,m):return {x:sha(l/(m+x)) for x in exts if (l/(m+x)).is_file()}
def copy(m,l):
    (obj/m).parent.mkdir(exist_ok=True,parents=True)
    for x in exts:
        f=l/(m+x)
        if f.exists():shutil.copyfile(f,obj/(m+x))
@functools.cache
def visit(m):return {m}.union(*(visit(d) for d in base[m]['imports']))
changes=set(); rec={}; pending=set()
for m,b in base.items():
    ow=b['owner']
    if ow=='research':
        f=a.parent_stage/'src'/(m+'.lean');l=a.parent_stage/'olean'
        assert sha(f)==b['source'] and facets(l,m)==b['facets'], m
        dest=src/(m+'.lean');dest.parent.mkdir(exist_ok=True,parents=True)
        if not dest.exists():shutil.copyfile(f,dest)
        f=dest
        if sha(f)!=b['source']:changes.add(m)
    else:
        root=a.product if ow=='production' else a.product/'.lake/packages/Cli'
        f=root/(m+'.lean');l=root/'.lake/build/lib/lean'
        if ow=='production':assert hashlib.sha256(subprocess.check_output(['git','-C',root,'show','HEAD:lean/'+m+'.lean'])).hexdigest()==sha(f),m
        copy(m,l)
        if sha(f)!=b['source'] or facets(obj,m)!=b['facets']:changes.add(m)
    rec[m]=dict(source=sha(f),owner=ow,file=str(f),deps=b['imports'])
for m,r in rec.items():
    if r['owner']=='research':
        if visit(m)&changes:pending.add(m);r['state']='fresh'
        else:copy(m,a.parent_stage/'olean');r['state']='retained'
    else:r['state']='native'
    if m not in pending:r['facets']=facets(obj,m)
def check(m):
    f=Path(rec[m]['file'])
    imports=subprocess.check_output([sdk/'bin/lean','--deps',f],env=env,text=True).splitlines()
    imports=[str(Path(x).relative_to(obj).with_suffix('')) for x in imports if not Path(x).is_relative_to(sdk)]
    assert imports==rec[m]['deps'],m
def build(m):
    r=rec[m];check(m)
    for k in visit(m)-{m}:assert rec[k]['facets']==facets(obj,k),(m,k)
    with (logs/(m+'.log')).open('w') as s:
        res=subprocess.run([sdk/'bin/lean','-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',obj/(m+'.olean'),Path(r['file'])],cwd=src,env=env,stdout=s,stderr=subprocess.STDOUT)
    assert res.returncode==0,(m,(logs/(m+'.log')).read_text()[:1600])
    r['facets']=facets(obj,m)
    print('PASS',m,flush=True)
print('INPUT',sorted(changes),'REVERSE',sorted(pending),flush=True)
blocked=set()
while pending:
    waiting=pending|blocked
    ready=sorted(m for m in pending if not set(rec[m]['deps'])&waiting)
    if not ready:break
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as workers:
        running={m:workers.submit(build,m) for m in ready}
        for m,task in running.items():
            try:task.result()
            except Exception as exc:print('FAILED',m,str(exc)[:1200],flush=True);blocked.add(m)
    pending-=set(ready)
if blocked:
    (a.stage/'failed.json').write_text(json.dumps(dict(failed=sorted(blocked),waiting=sorted(pending))))
    raise SystemExit(1)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as workers:list(workers.map(check,rec))
for m,r in rec.items():r.pop('file')
(a.stage/'records.json').write_text(json.dumps(rec,sort_keys=True,indent=2)+'\n')
