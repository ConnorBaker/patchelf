"""Join the actual compiler inputs of the optional stages against the independently verified parent."""
import argparse,gzip,hashlib,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['lake','mathlib','parent','geometry','joined','base','out']:p.add_argument('--'+n,required=True,type=Path)
a=p.parse_args();here=Path(__file__).resolve().parent;load=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
previous=here.parent/'relocation-policy-independent';parent=json.loads(gzip.decompress((previous/'compiler-dependencies.json.gz').read_bytes()))
for n,entry in parent.items():assert sha(a.parent/'imports'/(n+'.olean'))==entry['artifact_sha256'],n
catalogue=parent.copy();selected=load(here/'sources.json')['modules'];final={}
for n,info in selected.items():
    source=here/info['file'] if info['from_package'] else a.base/info['file']
    rs=[r for w in (a.geometry,a.joined) for p in w.glob(n+'-*/record.json') if (r:=load(p))['status']=='pass'
        and r['source_sha256']==sha(source)==info['source_sha256'] and r['artifact_sha256']==info['artifact_sha256']]
    assert rs,n
    r=max(rs,key=lambda v:v['utc']);assert sha(a.joined/'imports'/(n+'.olean'))==r['artifact_sha256']
    assert r['compile_warning_free'] and set(r['axioms'])<={'Quot.sound','Classical.choice','propext'}
    final[n]=r
known={str(p.resolve()):p.stem for p in (a.joined/'imports').glob('*.olean')}
env={k:v for k,v in os.environ.items() if k in ('HOME','LANG','LC_ALL','TMPDIR','PATH')};env['LEAN_PATH']=str(a.joined/'imports')
env['LEAN_PATH']=subprocess.check_output([a.lake,'env','printenv','LEAN_PATH'],cwd=a.mathlib,env=env,text=True).strip()
for n,r in final.items():
    f=Path(r['snapshot']);deps={};external=[]
    for s in subprocess.check_output([a.lake.with_name('lean'),'--deps',f],cwd=a.mathlib,env=env,text=True).splitlines():
        path=Path(s).resolve()
        if str(path) in known:deps[known[str(path)]]=sha(path)
        elif path.is_relative_to(a.lake.parent.parent) or path.is_relative_to(a.mathlib):external.append(path.name)
        else:raise ValueError((n,path))
    lines=f.read_text().splitlines();catalogue[n]=dict(source_sha256=sha(f),artifact_sha256=r['artifact_sha256'],deps=deps,external=external,
        physical=len(lines),nonblank=sum(bool(l.strip()) for l in lines))
def closure(roots):
    seen=set();todo=list(roots)
    while todo:
        n=todo.pop()
        if n in seen:continue
        seen.add(n);todo.extend(catalogue[n]['deps'])
    return seen
roots=['EagerRunpath','EagerRunpathMain','EagerReadyMain','RelocationPublic','RelocationChoiceMain']
used=closure(roots);checks={}
for n in used:
    node=catalogue[n];assert sha(a.joined/'imports'/(n+'.olean'))==node['artifact_sha256']
    for k,bind in node['deps'].items():assert bind==catalogue[k]['artifact_sha256'],(n,k)
    descendants=closure([n])-{n}
    if n in final:
        r=final[n];assert all(r['imports'][k]==catalogue[k]['artifact_sha256'] for k in descendants)
        checks[n]=dict(owned=r['owned_declarations'],available=len(r['imports']),actual=len(descendants),axioms=r['axioms'])
    else:
        assert parent[n]==node and all(catalogue[k]['source_sha256']==parent[k]['source_sha256'] and
             catalogue[k]['artifact_sha256']==parent[k]['artifact_sha256'] for k in descendants),(n,'stale reverse')
assert set(final)==set(checks)
groups=[[r] for r in roots]+[['EagerRunpath','EagerRunpathMain'],['EagerRunpathMain','EagerReadyMain'],roots]
cost={}
for roots in groups:
    c=closure(roots);cost['+'.join(roots)]=dict(modules=len(c),physical=sum(catalogue[n]['physical'] for n in c),nonblank=sum(catalogue[n]['nonblank'] for n in c))
(a.out/'cost.json').write_text(json.dumps(cost,indent=2)+'\n')
(a.out/'compiler-dependencies.json.gz').write_bytes(gzip.compress(json.dumps({n:catalogue[n] for n in sorted(used)},sort_keys=True).encode(),mtime=0))
(a.out/'checked.json').write_text(json.dumps(dict(parent=419,modules=checks,totals={k:sum(v[k] for v in checks.values()) for k in ['owned','actual','available']}),indent=2)+'\n')
(a.out/'all-bindings.json.gz').write_bytes(gzip.compress(json.dumps({n:{'source':r['source_sha256'],'artifact':r['artifact_sha256'],'inputs':r['imports']} for n,r in final.items()},sort_keys=True).encode(),mtime=0))
print(cost)
