import pathlib,os,json,hashlib,subprocess as sp,graphlib,concurrent.futures as cf,time
D=pathlib.Path(__file__).parent;W=D/'joined';S=pathlib.Path(os.environ['PROOF_SDK']);old=json.load(open(D/'parent.json'));reverse=set(json.load(open(D/'reverse.json')))
selected=reverse|{k for k in old if not k.startswith(('Patchelf.','Cli.'))};deps={k:set(r['direct']) for k,r in old.items()}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rel=lambda k,ex:pathlib.Path(k.replace('.','/')+ex)
env=dict(os.environ,PATH=str(S)+':'+os.environ['PATH'],LEAN_PATH=str(W),PREFIX_INPUT=str(D/'original.elf'))
def build(k):
 t=time.monotonic();f=rel(k,'.lean');ck=[sha(W/f),{n:sha(W/rel(n,'.olean')) for n in deps[k]}]
 done=D/'logs'/(k+'.done')
 if done.exists() and json.loads(done.read_text())==ck:return True
 r=sp.run([S/'lean','-s','131072','-DwarningAsError=true','-o',rel(k,'.olean'),f],cwd=W,env=env,text=True,capture_output=True)
 (D/'logs'/(k+'.log')).write_text(r.stdout+r.stderr)
 if r.returncode:return False
 (D/'logs'/(k+'.done')).write_text(json.dumps(ck))
 return True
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
r={'selected':sorted(selected),'failed':sorted(failed),'blocked':sorted(blocked)};(D/'build-result.json').write_text(json.dumps(r,indent=2)+'\n')
print('FINISHED',len(selected),'failed',sorted(failed),'blocked',sorted(blocked),flush=True)
