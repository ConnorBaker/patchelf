from pathlib import Path as P
import sys,subprocess as sp,struct,hashlib,json,os,shutil
w=P(sys.argv[1]);e=w/'extent';elf=(w/'full').read_bytes();u=lambda b,i:struct.unpack_from('<I',b,i)[0];h=lambda b,i:struct.unpack_from('<H',b,i)[0]
ph=next(x for x in range(u(elf,28),u(elf,28)+h(elf,42)*h(elf,44),h(elf,42)) if u(elf,x)==2)
s=u(elf,32);ss=h(elf,46);ns=h(elf,48);sh=next(s+i*ss for i in range(ns) if u(elf,s+i*ss+4)==6)
names=u(elf,s+h(elf,50)*ss+16);c=next(s+i*ss for i in range(ns) if elf[names+u(elf,s+i*ss):].split(b'\0',1)[0]==b'.comment')
sdk=P.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin';res={}
for key,pos in [('free',None),('owned-size',ph+16),('neighbor',ph+8),('owned-padding',u(elf,sh+16)+u(elf,sh+20))]:
 b=bytearray(elf)
 if pos is not None:
  for slot,value in [(8,0),(16,pos),(20,1),(36,0)]:struct.pack_into('<I',b,c+slot,value)
 f=e/(key+'.so');f.write_bytes(b);target=e/(key+'.out');target.write_bytes(b'SENTINEL')
 cmd=[sdk/'lean','--load-dynlib='+str(w/'posix.so'),'--run',w/'Public.lean','--add-debug-tag','--output',target,f];r=sp.run(cmd,env=dict(os.environ,LEAN_PATH=str(w/'triallib')),capture_output=True)
 body=target.read_bytes();rec=dict(exit=r.returncode,error=r.stderr.decode().strip(),untouched=body==b'SENTINEL')
 if not r.returncode:
  rec.update(sizes=[u(body,x) for x in [ph+16,ph+20,sh+20]],sha=hashlib.sha256(body).hexdigest(),header_diff=[i for i in range(len(body)) if b[i]!=body[i] and (i<u(b,28)+h(b,42)*h(b,44) or i>=s)])
  assert rec['sizes']==[232]*3
 else:assert rec['untouched']
 pkg=w/'package';shutil.copy(w/'source',pkg/'program');(pkg/'program').chmod(0o755);shutil.copy(w/'libbar',pkg/'lib/libbar.so')
 for obj,label in [(f,'original'),(target,'output')]:
  if label=='output' and r.returncode:continue
  shutil.copy(obj,pkg/'lib/libfoo.so')
  guest=sp.run([w/'guest/usr/bin/qemu-mipsel-static','-L',w/'guest/cross-mips/prefix/usr/mipsel-linux-gnu','-E','LD_LIBRARY_PATH='+str(pkg/'lib'),pkg/'program'],capture_output=True)
  rec[label+'_guest']=guest.returncode;assert guest.returncode==46
 res[key]=rec
print(json.dumps(res,indent=2));assert [r['exit']==0 for r in res.values()]==[True,False,True,False]
