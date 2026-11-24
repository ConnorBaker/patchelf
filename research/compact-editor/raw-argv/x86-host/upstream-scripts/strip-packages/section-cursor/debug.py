from pathlib import Path
import sys, hashlib, subprocess as sp, struct
sys.path.insert(0,sys.argv[1])
from protection import CODE
from packages import table
d=Path.cwd()
for prot in ('relro','norelro'):
 for code in ('separate-code','noseparate-code'):
  name=prot+'-'+code
  p=d/name
  sp.run(['cc','-fPIE','-pie','-fuse-ld=bfd',f'-Wl,-z,{prot},-z,{code},--spare-dynamic-tags=1','-x','c','-','-o',p],input=CODE.encode(),check=True)
  b=bytearray(p.read_bytes());i,dyn,_,es,spare=table(b);assert not spare
  k=next(i for i,(t,_) in enumerate(es) if t==21);struct.pack_into('<Q',b,dyn[2]+16*k,16);p.write_bytes(b)
  original=sp.check_output([p]).strip().decode()
  seen=[]
  for exe in map(lambda e:Path(e).resolve(),sys.argv[2:]):
   out=d/(name+'.out');out.write_bytes(b'sentinel');out.chmod(0o755)
   r=sp.run([exe,'--add-debug-tag','--output',out,p],capture_output=True)
   if r.returncode:
    assert out.read_bytes()==b'sentinel';seen.append((r.returncode,r.stderr.strip().decode(),None))
   else:seen.append((0,sp.check_output([out]).strip().decode(),hashlib.sha256(out.read_bytes()).hexdigest()))
  assert seen[0]==seen[1]
  print(name,'original',original,'final',seen[0])
