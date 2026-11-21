"""Check the actual named counted operand after reopening the final interpreter."""
import json,os,subprocess,struct,sys,tempfile
from pathlib import Path
editor,lean,lib,source,probe,output=map(Path,sys.argv[1:])
res={}
with tempfile.TemporaryDirectory() as tmp:
 d=Path(tmp)
 for name,raw in [('counted',b'/a\x00\xffT'),('short',b'/a')]:
  operand=d/'request';operand.write_bytes(raw);target=d/'emitted'
  subprocess.run([editor,'--set-interpreter','@'+str(operand),'--output',target,source],check=True)
  b=bytearray(target.read_bytes());sh=struct.unpack_from('<I',b,32)[0];stride,n,idx=struct.unpack_from('<HHH',b,46)
  sects=[struct.unpack_from('<10I',b,sh+i*stride) for i in range(n)]
  tab=sects[idx][4];s=next(s for s in sects if bytes(b[tab+s[0]:]).split(b'\0',1)[0]==b'.interp')
  wire=bytes(b[s[4]:s[4]+s[5]]);assert wire.startswith(raw+b'\0')
  def inspect():
   p=subprocess.run([lean,'--run',probe,source,target,operand],check=True,capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=str(lib)))
   return p.stdout.strip().splitlines()
  r=inspect();assert r[-1]=='Except.ok ()',r
  res[name]=dict(raw=raw.hex(),named=wire.hex(),observed=r)
  if name=='counted':
   b[s[4]+4]^=1;target.write_bytes(b);rr=inspect()
   assert r[:-1]==rr[:-1] and 'named .interp' in rr[-1],(r,rr)
   res[name]['afterVisibleTailChange']=rr
 output.write_text(json.dumps(res,indent=2)+'\n')
