import pathlib,os,json,gzip,hashlib,subprocess as sp,graphlib,concurrent.futures as cf
R=pathlib.Path(__file__).parent;W=R/'combined';L=R/'combined-logs';L.mkdir(exist_ok=True);S=pathlib.Path(os.environ['PROOF_SDK']);a=json.load(gzip.open(R/'combined-parent.json.gz'));selected=set(json.load(open(R/'combined-reverse.json')));deps={k:set(r['deps']) for k,r in a.items()}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rel=lambda k,ex:pathlib.Path(k.replace('.','/')+ex)
env=dict(os.environ,PATH=str(S)+':'+os.environ['PATH'],LEAN_PATH=str(W))
def build(k):
 ck=[sha(W/rel(k,'.lean')),{n:sha(W/rel(n,'.olean')) for n in deps[k]}];done=L/(k+'.done')
 if done.exists() and json.loads(done.read_text())==ck:return True
 for ex in a[k]['facets']:
  if ex=='.lean':continue
  f=W/rel(k,ex)
  if f.exists():f.unlink()
 r=sp.run([S/'lean','-s','131072','-DwarningAsError=true','-o',rel(k,'.olean'),rel(k,'.lean')],cwd=W,env=env,text=True,capture_output=True)
 (L/(k+'.log')).write_text(r.stdout+r.stderr)
 if r.returncode:return False
 done.write_text(json.dumps(ck));return True
order=graphlib.TopologicalSorter({k:deps[k]&selected for k in selected});order.prepare();pending={};failed=set();blocked=set()
with cf.ThreadPoolExecutor(max_workers=4) as pool:
 while order.is_active():
  for k in order.get_ready():
   if deps[k]&(failed|blocked):blocked.add(k);order.done(k)
   else:pending[pool.submit(build,k)]=k
  if pending:
   for f in cf.wait(pending,return_when=cf.FIRST_COMPLETED)[0]:
    k=pending.pop(f)
    if not f.result():failed.add(k);print('FAIL',k,flush=True)
    order.done(k)
r={'selected':sorted(selected),'failed':sorted(failed),'blocked':sorted(blocked)};(R/'combined-build-result.json').write_text(json.dumps(r,indent=2)+'\n');print('FINISHED',len(selected),'failed',sorted(failed),'blocked',sorted(blocked),flush=True)
