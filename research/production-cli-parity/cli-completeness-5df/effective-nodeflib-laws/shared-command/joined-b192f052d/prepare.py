from pathlib import Path
import os,json,gzip,hashlib,subprocess as sp,shutil
D=Path(__file__).parent;L=D/'lower';S=Path(os.environ['PROOF_SDK']);low=json.load(gzip.open(D/'main.json.gz'));k='Patchelf.Elf.PathRoleRequest';f=Path(k.replace('.','/')+'.lean');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();e=dict(os.environ,LEAN_PATH=str(L));dr={str((p:=Path(x)).relative_to(L).with_suffix('')).replace('/','.'):sha(p) for x in sp.check_output([S/'lean','--deps',f],cwd=L,env=e,text=True).splitlines() if Path(x).is_relative_to(L)};prev=json.load(gzip.open(D/'previous-lower.json.gz'));assert sha(L/f)==prev[k]['source'];assert dr==prev[k]['deps'];r=dict(source=sha(L/f),artifact=sha((L/f).with_suffix('.olean')),deps=dr,facets={ex:sha((L/f).with_suffix(ex)) for ex in ['.lean','.olean','.ir','.olean.private','.olean.server'] if (L/f).with_suffix(ex).exists()});assert r['artifact']==prev[k]['artifact'];low[k]=r;(D/'lower.json.gz').write_bytes(gzip.compress(json.dumps(low,sort_keys=True).encode(),mtime=0));print('outsidePathRoleRequest complete source+deps+fresh artifact match42bf',flush=True)
for n in ['public','cache','retry']:
 q=D/n;old=json.load(gzip.open(q/'bindings.json.gz'));shutil.copyfile(q/'bindings.json.gz',q/'previous.json.gz');new={k:(low[k] if k in low else v) for k,v in old.items()}
 def add(k):
  if k not in new:new[k]=low[k]
  for d in new[k].get('deps',new[k].get('direct')):
   if d not in new:add(d)
 for k in list(new):add(k)
 (q/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(new,sort_keys=True).encode(),mtime=0));print(n,len(old),'->',len(new),flush=True)
 for f in L.rglob('*'):
  if f.is_file():
   p=q/'joined'/f.relative_to(L);p.parent.mkdir(parents=True,exist_ok=True);os.link(f,p)
