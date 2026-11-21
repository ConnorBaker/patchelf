"""Standalone and grouped publication, relocated i386 consumer, live dependency withdrawal."""
from pathlib import Path
import hashlib,json,os,sys,subprocess,shutil,tempfile,itertools
d=Path(sys.argv[1]);h=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
 w=Path(tmp);guest=w/'rt/lib';guest.mkdir(parents=True);shutil.copy2(d/'usr/i686-linux-gnu/lib/ld-linux.so.2',guest)
 report={}
 for name,text,force,mode in itertools.product(('absent.so','libconsumer.so'),('.','$ORIGIN/libs'),(False,True),('standalone','same-abi','changed-abi')):
  src=d/'inputs'/name; b=src.read_bytes();row=report[str((name,text,force,mode))]={'src':h(b)}
  for ed in ('previous','candidate'):
   sub=w/'pkg';sub.mkdir(); dest=sub/'libconsumer.so';dest.write_bytes(b'SENTINEL');dest.chmod(0o640)
   provider=sub if text=='.' else sub/'libs';provider.mkdir(exist_ok=True)
   shutil.copy2(d/'inputs/app',sub/'app');(sub/'app').chmod(0o755);shutil.copy2(d/'inputs/libdep.so',provider/'libdep.so')
   opt=[] if mode=='standalone' else ['--set-os-abi','sysv' if mode=='same-abi' else 'linux']
   p=subprocess.run([d/ed,*opt,*(['--force-rpath'] if force else []),'--output',dest,'--set-rpath',text,src],capture_output=True)
   raw=dest.read_bytes();result=row[ed]={'status':p.returncode,'sha':h(raw),'stderr':p.stderr.decode(),'stdout':p.stdout.decode()}
   assert src.read_bytes()==b and dest.stat().st_mode&0o777==0o640
   if p.returncode: assert raw==b'SENTINEL'
   else:
    q=w/'moved';sub.rename(q)
    def run():
     p=subprocess.run([d/'usr/bin/qemu-i386-static','-L',guest.parent,'-E','LD_DEBUG=bindings','./app'],cwd=q,env={'LC_ALL':'C'},capture_output=True)
     line=[s.split(':',1)[-1].strip().replace(str(q),'$PKG') for s in p.stderr.decode().splitlines() if 'libconsumer.so [0] to' in s and 'answer' in s]
     return [p.returncode,line,'libdep.so: cannot open' in p.stderr.decode()]
    result['guest']=run();assert result['guest'][0]==42 and len(result['guest'][1])==1
    (q/(provider/'libdep.so').relative_to(sub)).unlink();result['withdrawn']=run();assert result['withdrawn'][0]==127 and result['withdrawn'][2]
    q.rename(sub)
   shutil.rmtree(sub)
 (d/'packages.json').write_text(json.dumps(report,sort_keys=True,indent=2))
