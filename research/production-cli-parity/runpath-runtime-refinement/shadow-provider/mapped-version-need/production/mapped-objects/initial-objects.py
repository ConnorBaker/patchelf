from pathlib import Path
import sys,tempfile,subprocess,hashlib,json,shutil,struct
src,exe,q,root,out=map(Path,sys.argv[1:])
result={}
with tempfile.TemporaryDirectory() as name:
 w=Path(name);shutil.copytree(src/'a',w/'a')
 for k in ('same-object','same-provider','shadow-object','shadow-provider','bss-shadow-object','bss-zero','bss-zero-wide','equal-high','adjacent'):
  obj=bytearray((src/(k if (src/k).exists() else 'shadow-object')).read_bytes());sh=struct.unpack_from('<I',obj,32)[0];base=sh+9*40
  if k.startswith('bss-'):
   struct.pack_into('<I',obj,base+4,8);struct.pack_into('<I',obj,base+16,0xffffff00)
  if k in ('bss-zero','bss-zero-wide','equal-high','adjacent'):
   va,size={'bss-zero':(0xb008,4),'bss-zero-wide':(0xc008,0x10000),'equal-high':(0x85a6,1),'adjacent':(0x85a8,1)}[k]
   if k.startswith('bss-'):
    struct.pack_into('<III',obj,base+12,va,0xffffff00,size)
    struct.pack_into('<I',obj,52+8*32+20,va+size-0xaff4)
   struct.pack_into('<II',obj,0x4004+7*16+4,va,size)
   struct.pack_into('<i',obj,0x2029,va-0x9025)
  f=w/k;f.write_bytes(obj);f.chmod(0o755);t=w/(k+'.out');t.write_bytes(b'untouched');t.chmod(0o755)
  def guest(path):
   return subprocess.run([q,'-L',root,'-U','LD_PRELOAD','-E','LD_LIBRARY_PATH='+str(w/'a'),path],capture_output=True,timeout=25).returncode
  r=subprocess.run([exe,'--replace-needed','libchoice.so','other.so','--output',t,f],capture_output=True,timeout=40)
  def obs(b):
   addr=struct.unpack_from('<I',b,0x6fc8)[0];p=0x5000+addr-0x8000
   return [hex(addr),struct.unpack_from('<I',b,p+4)[0]]
  v={'source':hashlib.sha256(obj).hexdigest(),'before':guest(f),'status':r.returncode,'diagnostic':r.stderr.decode().strip(),'sha':hashlib.sha256(t.read_bytes()).hexdigest(),'src_chain':obs(obj)}
  if r.returncode==0:v.update(after=guest(t),dst_chain=obs(t.read_bytes()))
  else:assert t.read_bytes()==b'untouched'
  result[k]=v
out.write_text(json.dumps({'binary':hashlib.sha256(exe.read_bytes()).hexdigest(),'cases':result},indent=2)+'\n')
for k,row in result.items():print(k,row['before'],row['status'],row.get('after'),row.get('dst_chain'),row['diagnostic'])
