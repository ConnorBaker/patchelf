"""Transfer the existing common command checker to a newly checked i386/library prefix."""
import gzip,json,subprocess as sp,sys,hashlib,graphlib,time,os,argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for n in ['prefix','prior','peer','output','sdk-bin']:p.add_argument('--'+n,required=True,type=Path)
args=p.parse_args()
w=args.prefix.resolve();q=args.output.resolve();q.mkdir(exist_ok=True);sdk=args.sdk_bin.resolve();env=dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=str(w))
a=json.load(gzip.open(args.peer));b=json.load(gzip.open(args.prior));chosen=b|a
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def material(name):return tuple(w/Path(*name.split('.')).with_suffix(e) for e in ('.lean','.olean'))
for k,r in chosen.items():
 f,o=material(k)
 assert r['source']==digest(f) and r['artifact']==digest(o),k
 assert all(digest(f.with_suffix(e))==h for e,h in r['facets'].items())
parents={k:set(r['direct']) for k,r in chosen.items()}
different={k for k in a if a[k]!=b[k]};changed=set(different)
for k in graphlib.TopologicalSorter(parents).static_order():
 if k not in a and parents[k]&changed:changed.add(k)
todo=changed-a.keys()
(q/'affected.json').write_text(json.dumps(sorted(todo),indent=2))
def build(k):
 f,o=material(k); assert not b[k]['facets'],k
 o.unlink(missing_ok=True)
 r=sp.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',o.relative_to(w),f.relative_to(w)],cwd=w,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
 (q/(k+'.log')).write_text(r.stdout)
 if r.returncode:raise ValueError(f'{k}: {r.stdout}')
 print('checked',k,flush=True)
sorter=graphlib.TopologicalSorter({k:parents[k]&todo for k in todo});sorter.prepare()
pending={}
with ThreadPoolExecutor(max_workers=4) as pool:
 while sorter.is_active():
  for k in sorter.get_ready():pending[pool.submit(build,k)]=k
  done,_=wait(pending,return_when=FIRST_COMPLETED)
  for future in done:
   k=pending.pop(future);future.result();sorter.done(k)
def read(k):
 f,o=material(k);r={**chosen[k],'artifact':digest(o)}
 result=sp.check_output([sdk/'lean','--deps',f.relative_to(w)],cwd=w,env=env,text=True)
 direct={}
 for f in map(Path,result.splitlines()):
  if f.is_relative_to(w):direct['.'.join(f.relative_to(w).with_suffix('').parts)]=digest(f)
 assert set(direct)==parents[k],k;r['direct']=direct
 if k not in todo:assert r==chosen[k],k
 return k,r
with ThreadPoolExecutor(max_workers=4) as pool:rows=dict(pool.map(read,sorted(chosen)))
for k,r in rows.items():assert r['direct']=={p:rows[p]['artifact'] for p in r['direct']}
(q/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0))
sp.run([sdk/'leanchecker','PackageCommands','GroupMain','Standalone','ModeLiteralRun','OrderPhase','LiteralArgs','FileIngress'],cwd=w,env=env,check=True)
print(f'{len(rows)} bound modules, {len(todo)} fresh research compiles, seven kernel checks passed')
