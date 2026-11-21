import argparse,gzip,json,os,subprocess as sp,sys,graphlib,hashlib
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from pathlib import Path
d=Path(sys.argv[1]).resolve(); w=d/'lib';sdk=Path(sys.argv[2]).resolve();env=dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=str(w))
load=lambda p:json.load(gzip.open(p));peer=load(d/'peer.gz');a=load(d/'old.gz');b=load(d/'bare.gz')
rows=b|a|peer
parents={k:set(r['direct']) for k,r in rows.items()};parents['ThreeCommands']={'PackageCommands','PublicFile'}
extra=parents.keys()-peer.keys()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(k):
 f=w/(k+'.lean');o=f.with_suffix('.olean')
 if k in rows:assert sha(f)==rows[k]['source'],k
 cmd=[sdk/'lean','-s','131072','-DwarningAsError=true','-o',o.name,f.name]
 r=sp.run(cmd,cwd=w,env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
 (d/'logs'/(k+'.log')).write_text(r.stdout)
 if r.returncode:raise ValueError(k+' '+r.stdout)
 print('checked',k,flush=True)
sort=graphlib.TopologicalSorter({k:parents[k]&extra for k in extra});sort.prepare();jobs={}
with ThreadPoolExecutor(max_workers=4)as pool:
 while sort.is_active():
  for k in sort.get_ready():jobs[pool.submit(run,k)]=k
  for fut in wait(jobs,return_when=FIRST_COMPLETED)[0]:name=jobs.pop(fut);fut.result();sort.done(name)
def read(k):
 f=w/Path(*k.split('.')).with_suffix('.lean');o=f.with_suffix('.olean');deps={}
 for p in map(Path,sp.check_output([sdk/'lean','--deps',f.relative_to(w)],cwd=w,env=env,text=True).splitlines()):
  if p.is_relative_to(w):deps['.'.join(p.relative_to(w).with_suffix('').parts)]=sha(p)
 assert set(deps)==parents[k],k;lines=f.read_text().splitlines()
 r=dict(source=sha(f),artifact=sha(o),direct=deps,physical=len(lines),nonblank=sum(bool(s.strip()) for s in lines),facets={e:sha(f.with_suffix(e))for e in ['.ir','.olean.server','.olean.private'] if f.with_suffix(e).is_file()})
 if k in peer:assert r==peer[k],k
 return k,r
with ThreadPoolExecutor(max_workers=5)as p:out=dict(p.map(read,parents))
for k,r in out.items():assert r['direct']=={p:out[p]['artifact']for p in r['direct']}
(d/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(out,sort_keys=True).encode(),mtime=0))
sp.run([sdk/'leanchecker','ThreeCommands','PackageCommands','GroupMain','Standalone','PublicFile','ModeLiteralRun','OrderPhase','LiteralArgs','FileIngress'],env=env,cwd=w,check=True)
print('PASS',len(out),len(extra),sum(len(r['direct'])for r in out.values()),flush=True)
