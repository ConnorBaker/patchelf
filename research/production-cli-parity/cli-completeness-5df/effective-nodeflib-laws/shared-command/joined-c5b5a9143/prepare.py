from pathlib import Path
import gzip,json,hashlib,subprocess as sp,os,shutil
D=Path(__file__).parent;L=D/'lower';S=Path(os.environ['PROOF_SDK']);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();old=json.load(gzip.open(D/'previous-lower.json.gz'));native=json.load(gzip.open(D/'native-main.json.gz'));low={}
for k,r in native.items():
 f=Path(k.replace('.','/')+'.lean');assert sha(L/f)==r['source'],k
 for ex,h in r['facets'].items():assert sha((L/f).with_suffix(ex))==h,(k,ex)
 low[k]=dict(source=r['source'],artifact=r['facets']['.olean'],facets=r['facets'],deps=r.get('direct',r.get('deps')),physical=r['physical'],nonblank=r['nonblank'])
assert all(low[k]['artifact']==h for r in low.values() for k,h in r['deps'].items())
assert [k for k,r in low.items() if k not in old or r['source']!=old[k]['source']]==['Patchelf.Elf.OrderedAdd']
(D/'main.json.gz').write_bytes(gzip.compress(json.dumps(low,sort_keys=True).encode(),mtime=0))
k='Patchelf.Elf.PathRoleRequest';f=Path(k.replace('.','/')+'.lean');env=dict(os.environ,LEAN_PATH=str(L),PATH=str(S)+':'+os.environ['PATH']);p=sp.run([S/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],cwd=L,env=env,stdout=sp.PIPE,stderr=sp.STDOUT);(D/'outside.log').write_bytes(p.stdout);assert p.returncode==0,p.stdout.decode();ds={str(Path(x).relative_to(L).with_suffix('')).replace('/','.'):sha(Path(x)) for x in sp.check_output([S/'lean','--deps',f],cwd=L,env=env,text=True).splitlines() if Path(x).is_relative_to(L)};assert ds==old[k]['deps'];assert sha((L/f).with_suffix('.olean'))==old[k]['artifact'];low[k]=dict(old[k]);(D/'lower.json.gz').write_bytes(gzip.compress(json.dumps(low,sort_keys=True).encode(),mtime=0))
for n in ['public','cache','retry']:
 q=D/n;prior=json.load(gzip.open(q/'previous.json.gz'));rows={k:low[k] if k in low else r for k,r in prior.items()}
 def add(k):
  if k not in rows:rows[k]=low[k]
  for d in rows[k]['deps']:
   if d not in rows:add(d)
 for k in list(rows):add(k)
 (q/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0))
 for f in L.rglob('*'):
  if f.is_file():
   t=q/'joined'/f.relative_to(L);t.parent.mkdir(parents=True,exist_ok=True);os.link(f,t)
print('PASS single canonical145 lower + independent unchanged PathRoleRequest; one source change OrderedAdd',flush=True)
