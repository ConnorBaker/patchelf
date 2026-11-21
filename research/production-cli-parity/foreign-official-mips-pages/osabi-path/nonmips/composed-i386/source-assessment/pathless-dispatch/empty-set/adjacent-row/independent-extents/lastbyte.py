from pathlib import Path
import os,subprocess,struct,json,hashlib
def u(b,p):return struct.unpack_from('<I',b,p)[0]
def setu(b,p,x):struct.pack_into('<I',b,p,x)
def heads(b):
 ph,sh=struct.unpack_from('<II',b,28);ps,pn,ss,sn=struct.unpack_from('<4H',b,42)
 progs=[ph+i*ps for i in range(pn)]
 p,=[p for p in progs if u(b,p)==2];s,=[q for q in range(sh,sh+ss*sn,ss) if u(b,q+4)==6]
 return progs,p,s
def read(b):
 ps,p,s=heads(b);q,=[q for q in ps if u(b,q)==0x60000042]
 lens=[u(b,p+16),u(b,p+20),u(b,s+20)]
 return [lens,u(b,p+8)<=u(b,q+8)<u(b,p+8)+u(b,p+20),b[u(b,q+4)]]
b=bytearray(Path('src.elf').read_bytes());ps,p,s=heads(b)
for q,val in [(p+16,208),(p+20,240),(s+20,200)]:setu(b,q,val)
slot=u(b,p+4)+239;va=u(b,p+8)+239
b[slot]=0xa5;q,=[q for q in ps if u(b,q)==0x6474e551]
for j,x in [(0,0x60000042),(4,slot),(8,va),(16,1),(20,1)]:setu(b,q+j,x)
Path('watched-last').write_bytes(b);os.chmod('watched-last',0o755)
r={'source':read(b)}
for kind,cmd in [('candidate',['lean','--run','MainTrial.lean']),('reference',[os.environ['REFERENCE']])]:
 for force in (False,True):
  out=Path('last-out');out.write_bytes(b'sentinel');out.chmod(0o755)
  pr=subprocess.run(cmd+['--set-os-abi','linux',*(['--force-rpath'] if force else []),'--set-rpath','$ORIGIN/libs','--output','last-out','watched-last'],capture_output=True,text=True)
  row={'status':pr.returncode,'diagnostic':pr.stderr.strip()}
  if not pr.returncode:
   data=out.read_bytes();row['read']=read(data);row['sha']=hashlib.sha256(data).hexdigest()
   g=subprocess.run([os.environ['QEMU'],'-L',str(Path('guest').resolve()),str(out.resolve())],capture_output=True,text=True);row['guest']=[g.returncode,g.stdout.strip()]
  r[kind+str(force)]=row
print(json.dumps(r,indent=2,sort_keys=True))
