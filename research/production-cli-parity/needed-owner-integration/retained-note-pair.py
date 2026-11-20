"""Compare actual retained note and resolved providers on a single cache-invalidating edit."""
import argparse, hashlib, json, os, shutil, struct, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ('before','after','oracle','source','app','loader','libc-dir','provider-b','out'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args()
h=lambda b:hashlib.sha256(b).hexdigest()
def vendor(b):
 po=struct.unpack_from('<Q',b,32)[0];sw,n=struct.unpack_from('<HH',b,54)
 ph=[struct.unpack_from('<II6Q',b,po+i*sw) for i in range(n)]
 found=[]
 for typ,_,_,va,_,_,mem,al in ph:
  if typ!=4:continue
  offsets={l[2]+va-l[3] for l in ph if l[0]==1 and l[3]<=va and va+mem<=l[3]+l[5]}
  assert len(offsets)==1
  start=offsets.pop();end=start+mem;at=start;al=max(4,al)
  while at+12<=end:
   nl,dl,t=struct.unpack_from('<III',b,at)
   ns=at+12;ds=at+((12+nl+al-1)//al)*al
   if ns+nl>end or ds+dl>end:break
   if t==0x67123456:found.append([b[ns:ns+nl].hex(),b[ds:ds+dl].hex()])
   at=at+((ds+dl-at+al-1)//al)*al
 return found
original=a.source.read_bytes();start=vendor(original);assert start==[['','41424344']]
record={'source':h(original),'original_vendor':start,'tools':{k:h(getattr(a,k).read_bytes()) for k in ['before','after','oracle','loader']},'actions':{}}
with tempfile.TemporaryDirectory() as wd:
 wd=Path(wd);app=wd/'app';shutil.copy2(a.app,app);out=wd/'librequest.so'
 for k in ('before','after','oracle'):
  for label,flags in [('path',['--set-rpath',a.provider_b]),('compound',['--set-rpath',a.provider_b,'--replace-needed','libalias.so','libmark.so'])]:
   out.write_bytes(b'SENTINEL')
   result=subprocess.run([getattr(a,k),*flags,'--output',out,a.source],capture_output=True)
   b=out.read_bytes();row={'status':result.returncode,'diagnostic':result.stderr.decode().strip(),'destination':h(b)}
   if result.returncode==0:
    row['vendor']=vendor(b)
    row['path']=subprocess.check_output([a.oracle,'--print-rpath',out]).decode().strip()
    row['deps']=subprocess.check_output([a.oracle,'--print-needed',out]).decode().splitlines()
    loader=subprocess.run([a.loader,'--inhibit-cache','--library-path',a.libc_dir,app],cwd=wd,env={'LC_ALL':'C','LD_DEBUG':'libs'},capture_output=True)
    row['guest']=[loader.returncode,loader.stdout.decode().splitlines()]
    row['cached']=any(b'trying cached file=' in line for line in loader.stderr.splitlines())
   else:assert b==b'SENTINEL'
   assert a.source.read_bytes()==original
   record['actions'][k+'/'+label]=row
a.out.write_text(json.dumps(record,indent=2)+'\n')
