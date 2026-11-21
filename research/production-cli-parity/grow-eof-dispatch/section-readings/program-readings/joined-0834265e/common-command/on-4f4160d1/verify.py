from pathlib import Path
import concurrent.futures as cf,graphlib,gzip,hashlib,json,os,shutil,subprocess as sp,sys
d,s,repo,sdk=map(lambda p:Path(p).resolve(),sys.argv[1:]);w=d/'joined'; logs=d/'logs'
j=json.load(gzip.open(d/'old.gz'));donor=json.load(gzip.open(s/'changed/changed-ledger.gz'));rev='4f4160d102aedd37d83cdfce8a12b9947b376e76'
upper={k for k in j if k!='Patchelf' and not k.startswith(('Cli.','Patchelf.'))}; assert len(upper)==170
roots=upper|{'Patchelf.Main'}
names={}
def walk(k):
 if k in names:return
 names[k]=set(j[k]['direct']if k in upper else donor[k]['deps'])
 for dep in names[k]:walk(dep)
for k in roots:walk(k)
def stem(k):return Path(*k.split('.'))
def h(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def get(f):return next(p/f for p in [s/'changed',s/'selected']if (p/f).is_file())
def done(k):return logs/(k+'.done')
for k in names.keys()-upper:
 relative=stem(k);row=donor[k]
 for ext in ['.lean','.olean','.ir','.olean.private','.olean.server']:
  f=relative.with_suffix(ext);origin=get(f);dest=w/f;dest.parent.mkdir(exist_ok=True,parents=True)
  if not dest.exists():
   try:os.link(origin.resolve(),dest)
   except OSError:shutil.copyfile(origin,dest)
  assert h(dest)==h(origin)
  if ext=='.lean' and not k.startswith('Cli.'):assert dest.read_bytes()==sp.check_output(['git','-C',repo,'show',rev+':lean/'+str(f)]),k
  if ext in ['.lean','.olean']:assert h(dest)==row['source'if ext=='.lean'else'artifact'],k
 for dep,v in row['deps'].items():assert h(get(stem(dep).with_suffix('.olean')))==v
(d/'lower-released').touch()
env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+':'+os.environ['PATH'],PREFIX_INPUT=str(d/'original.elf'))
def build(k):
 f=w/(k+'.lean');o=w/(k+'.olean');ck=[h(f),{p:h(w/stem(p).with_suffix('.olean'))for p in names[k]}]
 if done(k).exists()and json.loads(done(k).read_text())==ck:return True
 r=sp.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',o.name,f.name],cwd=w,env=env,capture_output=True,text=True)
 (logs/(k+'.log')).write_text(r.stdout+r.stderr)
 if r.returncode or 'sorryAx' in r.stdout:return False
 if k in ['PublicWidthCases','CrossedCases']:assert r.stdout==(d/'previous'/('width-expected.log'if k=='PublicWidthCases'else'cross-expected.log')).read_text(),k
 done(k).write_text(json.dumps(ck));return True
order=graphlib.TopologicalSorter({k:names[k]&upper for k in upper});order.prepare();pending={};failed=set();blocked=set()
with cf.ThreadPoolExecutor(max_workers=4)as pool:
 while order.is_active():
  for k in order.get_ready():
   if names[k]&(failed|blocked):blocked.add(k);order.done(k)
   else:pending[pool.submit(build,k)]=k
  if pending:
   for fut in cf.wait(pending,return_when=cf.FIRST_COMPLETED)[0]:
    k=pending.pop(fut)
    if not fut.result():failed.add(k);print('FAIL',k,flush=True)
    order.done(k)
if failed:print('failed',sorted(failed),'blocked',sorted(blocked));sys.exit(1)
def read(k):
 f=w/stem(k).with_suffix('.lean');dd={}
 for z in sp.check_output([sdk/'lean','--deps',f.relative_to(w)],cwd=w,env=env,text=True).splitlines():
  p=Path(z)
  if p.is_relative_to(w):dd['.'.join(p.relative_to(w).with_suffix('').parts)]=h(p)
 assert set(dd)==names[k],(k,dd,names[k]);lines=f.read_text().splitlines()
 return k,dict(source=h(f),artifact=h(f.with_suffix('.olean')),facets={ex:h(f.with_suffix(ex))for ex in ['.ir','.olean.private','.olean.server']if f.with_suffix(ex).exists()},direct=dd,physical=len(lines),nonblank=sum(bool(l.strip())for l in lines))
with cf.ThreadPoolExecutor(max_workers=4)as pool:rows=dict(pool.map(read,names))
assert all(rows[k]['artifact']==hsh for r in rows.values()for k,hsh in r['direct'].items())
(d/'package/bindings.json.gz').write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0))
ks=['ThreeCommands','PackageCommands','GroupMain','PublicFile','Standalone','PublicFamily','WidthPublication','CrossedCommand','CrossedSource']
sp.run([sdk/'leanchecker',*ks],cwd=w,env=env,check=True)
print('PASS',len(rows),len(upper),sum(len(r['direct'])for r in rows.values()),len(ks),flush=True)
