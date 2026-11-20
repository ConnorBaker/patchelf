"""Remove the path role independently in one DYNAMIC, then shrink the other."""
import argparse,hashlib,json,shutil,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for x in ("world","editor","qemu","sysroot","out"): p.add_argument(x,type=Path)
a=p.parse_args(); w=a.out.resolve(); w.mkdir(exist_ok=False)
for name in ("a","b"): shutil.copytree(a.world/name,w/name)
raw=(a.world/'aa').read_bytes(); assert hashlib.sha256(raw).hexdigest()=="69f8cd1e0d751499e3cdd9e363308adc99ea373be68cf1530b1a10b597f67736"
q=lambda b:hashlib.sha256(b).hexdigest()
origins=((0x3f54,0x1000),(0x6f54,0x5000))
def view(buf):
 result=[]
 for pos,pool in origins:
  paths=[]
  for at in range(pos,pos+160,8):
   tag,ix=struct.unpack_from('<II',buf,at)
   if not tag: break
   if tag in (15,29):paths.append([tag,buf[pool+ix:buf.index(0,pool+ix)].decode()])
  result.append(paths)
 return result
def guest(path):
 return [subprocess.run([a.qemu,'-L',a.sysroot,*opt,path],env={'PATH':'/usr/bin:/bin'},capture_output=True,timeout=30).returncode for opt in ([],['-E','LD_LIBRARY_PATH='+str(w/'a')])]
report={}
for absent in (0,1):
 for original,wanted in (('relative','$ORIGIN/a'),('missing',''),('empty','')):
  for change in (False,True):
   name=f"{absent}-{original}-{change}"
   b=bytearray(raw); pos,_=origins[absent]; keep,pool=origins[1-absent]
   # Remove only the path row, retaining order, terminator, capacity, other table and pool.
   b[pos+8:pos+14*8]=b[pos+16:pos+15*8]
   if original=='missing':b[pool+21:pool+30]=b'/absent/a'
   elif original=='empty':struct.pack_into('<I',b,keep+12,0)
   src=w/(name+'.input');src.write_bytes(b);src.chmod(0o755)
   dest=w/(name+'.output');dest.write_bytes(b'sentinel')
   args=['--force-rpath'] if change else []
   r=subprocess.run([a.editor,*args,'--shrink-rpath','--output',dest,src],capture_output=True)
   after=dest.read_bytes();assert r.returncode==0,(name,r.stderr)
   dest.chmod(0o755); expected=[[],[]];expected[1-absent]=[[15 if change else 29,wanted]]
   assert view(after)==expected and src.read_bytes()==b,(name,view(after))
   if original!='missing' and not change: assert after==b
   report[name]=dict(source=q(b),output=q(after),before=view(b),after=expected,oldGuest=guest(src),newGuest=guest(dest))
print(json.dumps(report,indent=2))
