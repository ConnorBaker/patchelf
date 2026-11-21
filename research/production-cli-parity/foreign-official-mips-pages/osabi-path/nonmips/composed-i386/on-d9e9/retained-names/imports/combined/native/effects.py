"""Compare actual i386 file publication with the package and its runtime bindings."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile
stage,repo=map(Path,sys.argv[1:3]); q=repo/'research/production-cli-parity/foreign-official-mips-pages/osabi-path';base=q/'nonmips/composed-i386/on-d9e9';n=base/'retained-names'
H=lambda b:hashlib.sha256(b).hexdigest()
cases=runpy.run_path(str(base/'cases.py'));users=runpy.run_path(str(n/'pool-users/generate.py'));adjust=runpy.run_path(str(n/'imports/version-scope/patches.py'))['adjusted']; read=runpy.run_path(str(q/'nonmips/replay.py'))['read'];gold=json.loads((n/'imports/combined/results.json').read_bytes())
editors={'d9':stage/'older','8cc':stage/'previous','final':stage/'candidate','upstream':stage/'reference'}
def read_split(b):
 # This fixture's individually mapped bytes remain file-backed even where its
 # whole DT_STRTAB cannot be placed inside one LOAD. Read the actual names.
 field=lambda f,o:struct.unpack_from('<'+f,b,o)
 ph,sh=field('II',28)
 ps,pn,ss,sn=field('HHHH',42)
 prog=[field('8I',ph+i*ps) for i in range(pn)]
 sect=[field('10I',sh+i*ss) for i in range(sn)]
 def rows(at,end):
  out=[]
  for i in range(at,end,8):
   t,v=field('II',i)
   if t==0:return out
   out.append((t,v))
  raise ValueError('no dynamic terminator')
 def physical(va):
  candidates={h[1]+va-h[2] for h in prog if h[0]==1 and h[2]<=va<h[2]+h[4]}
  assert len(candidates)==1,(va,candidates)
  return candidates.pop()
 def names(rs,base,bound,one):
  result=[]
  for tag,index in rs:
   if tag not in (1,14,15,29,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff):continue
   text=bytearray()
   for i in range(index,bound):
    byte=b[one(base+i)]
    if byte==0:break
    text.append(byte)
   else:raise ValueError('unterminated name')
   result.append([tag,text.decode()])
  return result
 sd,=[s for s in sect if s[1]==6]; sp=sect[sd[6]]; pd,=[p for p in prog if p[0]==2]
 rd=rows(physical(pd[2]),physical(pd[2])+pd[4]); scalar=dict(rd)
 return dict(abi=b[7],abiVersion=b[8],machine=field('H',18)[0],section=names(rows(sd[4],sd[4]+sd[5]),sp[4],sp[5],lambda x:x),mapped=names(rd,scalar[5],scalar[10],physical))
result={'editors':{k:H(p.read_bytes())for k,p in editors.items()},'cases':{}}
with tempfile.TemporaryDirectory() as td:
 w=Path(td);cases['sources'](w);orig=(w/'i386').read_bytes()
 for k in ['indexed','indexed-short','weak','unused','unused-short','file','aux','partial','unselected']:
  b=bytearray(users['case'](orig,'aux' if k in ('partial','unselected') else k.split('-')[0]))
  if k in ('partial','unselected'):b=adjust(b,k)
  if k.endswith('-short'):struct.pack_into('<I',b,struct.unpack_from('<I',b,32)[0]+6*40+20,16)
  (w/k).write_bytes(b)
 (w/'source').write_bytes(orig);subprocess.run([sys.executable,base/'native/gen.py'],cwd=w,check=True)
 for name in ['indexed','indexed-short','weak','unused','unused-short','file','aux','partial','unselected']+[f'{tag}-{off}' for tag in (14,0x6ffffefb,0x7ffffffd)for off in (7,8)]:
  src=w/name;original=src.read_bytes();row=result['cases'][name]={'src':H(original),'editors':{}};dst=w/'out'
  for key,exe in editors.items():
   dst.write_bytes(b'sentinel');dst.chmod(0o640);args=['--set-os-abi','linux','--force-rpath','--set-rpath','.6','--output','out',name]
   p=subprocess.run([exe,*args],cwd=w,capture_output=True);b=dst.read_bytes();x=row['editors'][key]=dict(rc=p.returncode,stdout=p.stdout.decode(),stderr=p.stderr.decode(),sha=H(b),mode=oct(dst.stat().st_mode&0o777))
   if p.returncode: assert b==b'sentinel' and x['mode']=='0o640'
   else:
    try:x['reopened']=read(b)
    except (ValueError, UnicodeDecodeError):x['reopened']=read_split(b)
    x['changedByteOffsets']=[i for i,(a,v) in enumerate(zip(original,b))if a!=v] if len(original)==len(b) else None
   if key=='final':
    if name in gold:
     assert (x['rc'],x['sha'])==(gold[name]['status'],gold[name]['sha256']),(name,x)
     if x['rc']:assert x['stderr']=='patchelf: path edit changes an i386 version requirement or relocated import\n'
    else: assert bool(p.returncode)==name.endswith('-7'),(name,x)
   assert src.read_bytes()==original
 paths=['app','libconsumer.so','libdep.so','ld-linux.so.2']
 for k in paths:shutil.copy2(stage/'plain'/k,w/k)
 result['unversionedInputs']={k:H((w/k).read_bytes())for k in paths}
 rt=w/'guest/lib';rt.mkdir(parents=True);shutil.copy2(w/'ld-linux.so.2',rt/'ld-linux.so.2')
 def guest(pkg,dirs):
  p=subprocess.run([stage/'usr/bin/qemu-i386-static','-L',rt.parent,'-E','LD_LIBRARY_PATH='+dirs,'-E','LD_DEBUG=bindings','./app'],cwd=pkg,env={'LC_ALL':'C'},capture_output=True)
  trace=[s.split(':',1)[-1].strip() for s in p.stderr.decode().splitlines() if "normal symbol `answer'" in s]
  return [p.returncode,trace,'libdep.so: cannot open shared object file' in p.stderr.decode()]
 pkg=w/'package';pkg.mkdir();shutil.copy2(w/'app',pkg/'app');shutil.copy2(w/'libconsumer.so',pkg/'libconsumer.so');shutil.copy2(w/'libdep.so',pkg/'libdep.so')
 result['sourceGuest']=guest(pkg,'.');assert result['sourceGuest'][0]==42 and 'libconsumer.so' in result['sourceGuest'][1][0]
 result['unversioned']={}
 for key,exe in editors.items():
  dest=pkg/'edited/libconsumer.so';dest.parent.mkdir(exist_ok=True);dest.write_bytes(b'sentinel');dest.chmod(0o640)
  r=subprocess.run([exe,'--set-os-abi','linux','--set-rpath','.','--output',dest,pkg/'libconsumer.so'],capture_output=True)
  b=dest.read_bytes();x=result['unversioned'][key]=dict(status=r.returncode,stderr=r.stderr.decode(),sha=H(b))
  if r.returncode:assert b==b'sentinel'
  else:
   x['read']=read(b);x['published']=guest(pkg,'edited:.');moved=w/'relocated';pkg.rename(moved);x['moved']=guest(moved,'edited:.');(moved/'libdep.so').unlink();x['withdrawn']=guest(moved,'edited:.');shutil.copy2(w/'libdep.so',moved/'libdep.so');moved.rename(pkg)
   assert x['published'][0]==x['moved'][0]==42 and 'binding file edited/libconsumer.so [0] to ./libdep.so' in x['moved'][1][0] and x['withdrawn'][0]==127
 assert result['unversioned']['final']['status']==0
print(json.dumps(result,indent=1))
