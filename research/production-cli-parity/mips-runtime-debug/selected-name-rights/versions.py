from pathlib import Path
import os,subprocess,hashlib,json,sys,struct
w,z=map(Path,sys.argv[1:3]); binary=w/'guest/usr/bin/qemu-mipsel-static'
r=[]
for n in ['provider-both','provider-linked','provider-loaded','aux-both']:
 src=w/(n+'.elf'); out=z/(n+'.new')
 subprocess.run(['lean','--run',w/'Runner.lean','--force-rpath','--set-rpath','$ORIGIN/libs','--output',out,src],check=True)
 guest=subprocess.run([binary,'-L',w/'guest/cross-mips/prefix/usr/mipsel-linux-gnu',out],capture_output=True)
 interp=subprocess.run(['lean','--run',w/'Readings.lean',src,out],text=True,capture_output=True,check=True).stdout.strip()
 assert guest.returncode==46 and 'versions=true' in interp and 'objects=true' in interp
 r.append(dict(case=n,sha=hashlib.sha256(out.read_bytes()).hexdigest(),guest=guest.returncode,interpretation=interp))
(z/'versions.json').write_text(json.dumps(r,indent=2)+'\n')
