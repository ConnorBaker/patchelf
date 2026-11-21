import pathlib,os,json,hashlib,subprocess as sp,graphlib,concurrent.futures as cf
A=pathlib.Path(__file__).parent;W=A/'joined';S=pathlib.Path(os.environ.get('PROOF_SDK','/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'))
deps={k:set(v) for k,v in json.load(open(A/'deps.json')).items()};upper=set(deps)-set(json.load(open(A/'lower.json')))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(k,ex):return pathlib.Path(k.replace('.','/')+ex)
env=dict(os.environ,PATH=str(S)+':'+os.environ['PATH'])
env.update(LEAN_PATH=str(W),PREFIX_INPUT=str(A/'original.elf'))
def build(k):
 f=W/rel(k,'.lean');ck=[sha(f),{n:sha(W/rel(n,'.olean')) for n in deps[k]}];done=A/'logs'/(k+'.done')
 if done.exists() and json.loads(done.read_text())==ck:return True
 r=sp.run([S/'lean','-s','131072','-DwarningAsError=true','-o',rel(k,'.olean'),rel(k,'.lean')],cwd=W,env=env,text=True,capture_output=True)
 (A/'logs'/(k+'.log')).write_text(r.stdout+r.stderr)
 if r.returncode or 'sorryAx' in r.stdout:return False
 done.write_text(json.dumps(ck));return True
order=graphlib.TopologicalSorter({k:deps[k]&upper for k in upper});order.prepare();pending={};failed=set();blocked=set()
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
print('RESULT failed',sorted(failed),'blocked',sorted(blocked),flush=True)
(A/'build-result.json').write_text(json.dumps({'failed':sorted(failed),'blocked':sorted(blocked)},indent=2)+'\n')
