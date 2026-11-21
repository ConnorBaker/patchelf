"""Build one selected normal/product and external proof graph against the authenticated 357 prefix."""
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from pathlib import Path
import os,sys,gzip,json,graphlib,hashlib,re,shutil,subprocess as sp
d=Path(sys.argv[1]).resolve();rev=sys.argv[2];repo=Path(sys.argv[3]).resolve()
sdk=Path(os.environ['LEAN_SDK_BIN']).resolve() if 'LEAN_SDK_BIN' in os.environ else Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'
base='357a6fc95b31b7819382a364663a8fa4ebc81108'
git=lambda *args:sp.check_output(['git','-C',repo,*args]); load=lambda f:json.load(gzip.open(d/f))
product=load('357.gz');width=load('width.gz');cross=load('cross.gz');cut=load('prior.gz')
names={k:set(r['direct'])for k,r in (cut|width|cross|product).items()};w=d/'joined';w.mkdir(exist_ok=True)
(d/'logs').mkdir(exist_ok=True)
def rel(k):return Path(*k.split('.'))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
env=dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=str(w),PREFIX_INPUT=str(d/'original.elf'))
def deps(k):
 f=rel(k).with_suffix('.lean');s=(w/f).read_text()
 return set(x.group(1)for x in re.finditer(r'^\s*(?:(?:public|meta|private)\s+)*import\s+([A-Za-z0-9_.]+)',s,re.M) if x.group(1)in names)
changed=set()
for k,r in product.items():
 for ex,h in {'.lean':r['source'],'.olean':r['artifact'],**r['facets']}.items():
  p=d/'lib'/rel(k).with_suffix(ex);target=w/rel(k).with_suffix(ex);target.parent.mkdir(exist_ok=True,parents=True);assert sha(p)==h
  if not target.exists():
   try:os.link(p,target)
   except OSError:shutil.copyfile(p,target)
for path in git('diff','--name-only',base,rev,'--','lean').decode().splitlines():
 if not path.endswith('.lean'):continue
 f=Path(path).relative_to('lean');k='.'.join(f.with_suffix('').parts);names.setdefault(k,set())
 target=w/f;target.parent.mkdir(exist_ok=True,parents=True);target.unlink(missing_ok=True);target.write_bytes(git('show',rev+':'+path));changed.add(k)
for k in changed:names[k]=deps(k)
for k in (cut|width|cross).keys()-product.keys():
 f=d/'source'/(k+'.lean');target=w/(k+'.lean')
 if not target.exists():os.link(f,target)
todo=set(changed)
for k in graphlib.TopologicalSorter(names).static_order():
 if k not in product or names[k]&todo:todo.add(k)
# Resume only previously successful outputs from this exact selected run.
if (d/'selected-revision').exists():assert (d/'selected-revision').read_text().strip()==rev
else:(d/'selected-revision').write_text(rev+'\n')
def build(k):
 f=rel(k).with_suffix('.lean');o=f.with_suffix('.olean');stamp=d/'logs'/(k+'.done');cfg=[sha(w/f),{j:sha(w/rel(j).with_suffix('.olean'))for j in names[k]}]
 if stamp.exists() and json.loads(stamp.read_text())==cfg and (w/o).exists():return
 for e in ['.olean','.ir','.olean.server','.olean.private']:(w/rel(k).with_suffix(e)).unlink(missing_ok=True)
 x=sp.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',o,f],cwd=w,env=env,capture_output=True,text=True)
 (d/'logs'/(k+'.log')).write_text(x.stdout+x.stderr)
 if x.returncode or 'sorryAx' in x.stdout:raise ValueError(f'{k}\n{x.stdout}{x.stderr}')
 for n,expected in [('PublicWidthCases','width-expected.log'),('CrossedCases','cross-expected.log')]:
  if k==n:assert x.stdout==(d/expected).read_text() and not x.stderr,(k,x.stdout,x.stderr)
 stamp.write_text(json.dumps(cfg));print('checked',k,flush=True)
sort=graphlib.TopologicalSorter({k:names[k]&todo for k in todo});sort.prepare();queue={}
with ThreadPoolExecutor(max_workers=4)as pool:
 while sort.is_active():
  for k in sort.get_ready():queue[pool.submit(build,k)]=k
  for job in wait(queue,return_when=FIRST_COMPLETED)[0]:k=queue.pop(job);job.result();sort.done(k)
def read(k):
 f=w/rel(k).with_suffix('.lean');r={}
 for s in sp.check_output([sdk/'lean','--deps',f.relative_to(w)],cwd=w,env=env,text=True).splitlines():
  p=Path(s)
  if p.is_relative_to(w):r['.'.join(p.relative_to(w).with_suffix('').parts)]=sha(p)
 assert set(r)==names[k],(k,r,names[k])
 lines=f.read_text().splitlines()
 return k,dict(source=sha(f),artifact=sha(f.with_suffix('.olean')),direct=r,facets={e:sha(f.with_suffix(e))for e in ['.ir','.olean.private','.olean.server']if f.with_suffix(e).is_file()},physical=len(lines),nonblank=sum(bool(x.strip())for x in lines))
with ThreadPoolExecutor(max_workers=4)as pool:rows=dict(pool.map(read,names))
assert all(h==rows[j]['artifact']for r in rows.values()for j,h in r['direct'].items())
(d/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0))
kernels=['Patchelf','ThreeCommands','PackageCommands','GroupMain','PublicFile','Standalone','PublicFamily','WidthPublication','CrossedCommand','CrossedSource']
sp.run([sdk/'leanchecker',*kernels],check=True,cwd=w,env=env)
print('PASS',len(rows),len(todo),sum(len(r['direct'])for r in rows.values()),len(kernels),flush=True)
