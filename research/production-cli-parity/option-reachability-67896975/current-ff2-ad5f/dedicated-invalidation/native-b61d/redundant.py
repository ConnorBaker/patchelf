"""Remove a redundant direct dependency while the actual package still uses it transitively."""
from pathlib import Path
import hashlib,json,os,subprocess,shutil,sys,tempfile
d=Path(sys.argv[1]);h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cpp=Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf'
with tempfile.TemporaryDirectory() as td:
 w=Path(td);foo=w/'libfoo.so';bar=w/'libbar.so'
 for p in (foo,bar):shutil.copy2(d/'inputs-mips'/p.name,p)
 mid=w/'mid';src=w/'cached';out=w/'out'
 subprocess.run([cpp,'--add-needed','libbar.so','--output',mid,d/'inputs-mips/source'],check=True)
 subprocess.run([cpp,'--build-resolution-cache','--output',src,mid],check=True)
 def guest(p):
  p.chmod(0o755);q=subprocess.run([d/'mips/usr/bin/qemu-mipsel-static','-L',d/'mips/cross-mips/prefix/usr/mipsel-linux-gnu','-E','LD_LIBRARY_PATH='+str(w),p],cwd=w,env={'LC_ALL':'C'},capture_output=True)
  return [q.returncode,q.stdout.decode(),q.stderr.decode().replace(str(w),'$PKG')]
 r={'intermediate':h(mid),'input':h(src),'original':guest(src),'input-needed':subprocess.check_output([cpp,'--print-needed',src]).decode()}
 for ed in ('previous','candidate'):
  out.write_bytes(b'SENTINEL');q=subprocess.run([d/ed,'--remove-needed','libbar.so','--output',out,src],capture_output=True)
  v=r[ed]={'status':q.returncode,'stderr':q.stderr.decode(),'sha':h(out),'sentinel':out.read_bytes()==b'SENTINEL'}
  if q.returncode==0:
   v['needed']=subprocess.check_output([d/ed,'--print-needed',out]).decode();v['guest']=guest(out);bar.rename(w/'withheld');v['withheld']=guest(out);(w/'withheld').rename(bar)
 (d/'redundant.json').write_text(json.dumps(r,sort_keys=True,indent=2))
