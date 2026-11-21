"""Rebuild the historical external clients against a source-bound flat normal product."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import errno,shutil,time,sys,hashlib,graphlib,json,gzip,os,subprocess
d,product=map(lambda p:Path(p).resolve(),sys.argv[1:3]);name=sys.argv[3];p=d/name;w=p/'joined';sdk=Path(os.environ['PROOF_SDK']);log=p/'logs';log.mkdir(exist_ok=True)
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
read=lambda f:json.load(gzip.open(f))
def normalize(data):
 return {k:{'src':r['source'],'dep':r.get('direct',r.get('deps')),'f':{'.lean':r['source'],**({'.olean':r['artifact']}if 'artifact'in r else {}),**r['facets']}}for k,r in data.items()}
old=normalize(read(p/'prior.gz'));new=normalize(read(d/'lower.gz'))
donor=normalize(read(d/'historical/ledger.gz'))
def src(k,x):return Path(k.replace('.','/')+x)
def copy(path,dest,digest):
 assert h(path)==digest,(path,digest);dest.parent.mkdir(exist_ok=True,parents=True)
 if not dest.exists():
  try:os.link(path.resolve(),dest)
  except OSError as err:
   if err.errno!=errno.EXDEV:raise
   shutil.copyfile(path,dest)
 assert h(dest)==digest
def deps(k):return set(old[k]['dep'])
env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+':'+os.environ['PATH'],PREFIX_INPUT=str(d/'public/original.elf'))
graph={}
actions={}
upper=set(old)-set(new);assert len(upper)==(170 if name=='public' else 40)
for k in set(old)&set(new):
 r=new[k]
 for x,v in r['f'].items():copy(product/src(k,x),w/src(k,x),v)
 graph[k]=r
# A donor can be reused only when its own source and all transitive source, facets and edges agree.
matches={}
def previous_unchanged(k):
 if k in matches:return matches[k]
 if k not in graph or k not in donor:return False
 matches[k]=graph[k]==donor[k] and all(previous_unchanged(n)for n in graph[k]['dep'])
 return matches[k]
meta=json.loads((p/'adapters.json').read_text()) if (p/'adapters.json').exists() else {}
shared_names={'AuxiliaryFoldEq','ParentFold','ParentTransport','PoolRecords','FreshPool','ModeChainRead'}
def compile_module(k):
 f=w/src(k,'.lean');assert h(f)==meta.get(k,old[k]['src'])
 names=deps(k);dr={n:graph[n]['f']['.olean']for n in names}
 if name=='cache' and k in shared_names:
  fpub=d/'public/logs'/(k+'.record')
  for _ in range(1200):
   if fpub.exists():break
   time.sleep(.25)
  r=json.loads(fpub.read_text())
  assert r['src']==old[k]['src'] and r['dep']==dr,k
  for x,v in r['f'].items():copy(d/'public/joined'/src(k,x),w/src(k,x),v)
  graph[k]=r;actions[k]='shared public compiler'
 elif (log/(k+'.strict-binding')).is_file() and (cache:=json.loads((log/(k+'.strict-binding')).read_text()))['src']==h(f) and cache['dep']==dr and all(h(w/src(k,ext))==dig for ext,dig in cache['f'].items()):
  graph[k]=cache;actions[k]='strict'
 elif k in donor and old[k]['src']==donor[k]['src'] and dr==donor[k]['dep'] and all(previous_unchanged(n)for n in names):
  r=donor[k];actions[k]='retained';graph[k]=r
  for x,v in r['f'].items():copy(d/'historical'/src(k,x),w/src(k,x),v)
 else:
  b=subprocess.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',src(k,'.olean'),src(k,'.lean')],cwd=w,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
  (log/(k+'.log')).write_bytes(b.stdout)
  assert b.returncode==0 and b'sorryAx' not in b.stdout,(k,b.stdout[-1200:])
  fs={x:h(w/src(k,x))for x in ['.lean','.olean','.ir','.olean.private','.olean.server']if(w/src(k,x)).exists()}
  graph[k]={'src':h(f),'f':fs,'dep':dr};actions[k]='strict';(log/(k+'.strict-binding')).write_text(json.dumps(graph[k]))
 if name=='public' and k in shared_names:
  done=log/(k+'.record');tmp=done.with_suffix('.tmp');tmp.write_text(json.dumps(graph[k]));tmp.replace(done)
order=graphlib.TopologicalSorter({k:deps(k)&upper for k in upper});order.prepare();future={}
with ThreadPoolExecutor(max_workers=4)as pool:
 while order.is_active():
  for k in order.get_ready():future[pool.submit(compile_module,k)]=k
  for f in wait(future,return_when=FIRST_COMPLETED)[0]:
   k=future.pop(f);f.result();order.done(k)
def audit(k):
 r=graph[k];st=src(k,'.lean');lines=(w/st).read_text().splitlines()
 paths=subprocess.check_output([sdk/'lean','--deps',st],cwd=w,env=env,text=True).splitlines()
 actual={'.'.join(path.relative_to(w).with_suffix('').parts):h(path) for path in map(Path,paths) if path.is_relative_to(w)}
 assert actual==r['dep'] and all(v==h(w/src(k,x))for x,v in r['f'].items()),k
 row=dict(source=r['src'],direct=actual,physical=len(lines),nonblank=sum(bool(v.strip())for v in lines),facets={x:v for x,v in r['f'].items() if x!='.lean'})
 if name=='public':row['artifact']=row['facets'].pop('.olean')
 return k,row
with ThreadPoolExecutor(max_workers=4)as pool:out=dict(pool.map(audit,sorted(graph)))
(p/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(out,sort_keys=True).encode(),mtime=0));(p/'actions.json').write_text(json.dumps(actions,indent=2,sort_keys=True)+'\n')
roots=['OrdinaryCacheSource','EraseAfterSource','Primary']if name=='cache'else['ThreeCommands','PackageCommands','GroupMain','PublicFile','Standalone','PublicFamily','WidthPublication','CrossedCommand','CrossedSource']
subprocess.run([sdk/'leanchecker',*roots],cwd=w,env=env,check=True)
print(len(graph),sum(len(r['dep'])for r in graph.values()),sum(v=='strict'for v in actions.values()),'strict research',len(roots),'kernels')
