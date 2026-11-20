"""Use a PT_GNU_STACK physical-address word to hold an actual short interpreter pathname."""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import json

p=argparse.ArgumentParser(description=__doc__)
for key in ('source','out','editor'): p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args()
out=a.out.resolve()
out.mkdir()
src=a.source.read_bytes()
assert src[:6]==b'\x7fELF\x02\x01'
phoff,shoff=struct.unpack_from('<QQ',src,32)
phsz,phnum,shsz,shnum,_=struct.unpack_from('<HHHHH',src,54)
ph=[phoff+phsz*i for i in range(phnum)]
sh=[shoff+shsz*i for i in range(shnum)]
word=lambda fmt,b,pos:struct.unpack_from('<'+fmt,b,pos)[0]
interp=next(off for off in ph if word('I',src,off)==3)
stack=next(off for off in ph if word('I',src,off)==0x6474e551)
oldoff=word('Q',src,interp+8)
oldwide=word('Q',src,interp+32)
linked=next(off for off in sh if word('Q',src,off+24)==oldoff and word('Q',src,off+32)==oldwide)
orig=src[oldoff:oldoff+oldwide].split(b'\0')[0]
before,after=b'./i-\xff',b'./i-y'
for name in (before,after):os.symlink(orig,os.fsencode(out)+b'/'+name[2:])
slots={'shared-header':stack+24,'separate-body':oldoff}
report={'base_sha256':hashlib.sha256(src).hexdigest(),'editor_sha256':hashlib.sha256(a.editor.read_bytes()).hexdigest()}
def run(f):
 try:return subprocess.run([f],cwd=out,timeout=10,capture_output=True).returncode
 except OSError as e:return 'errno '+str(e.errno)
for which,slot in slots.items():
 data=bytearray(src)
 for off in (8,16,24):
  struct.pack_into('<Q',data,interp+off,word('Q',src,interp+off)+slot-oldoff)
 for off in (32,40):struct.pack_into('<Q',data,interp+off,len(before)+1)
 struct.pack_into('<Q',data,linked+16,word('Q',src,linked+16)+slot-oldoff)
 struct.pack_into('<QQ',data,linked+24,slot,len(before)+1)
 data[slot:slot+len(before)+1]=before+b'\0'
 case=out/(which+'.elf');case.write_bytes(data);case.chmod(0o755)
 j={'input':hashlib.sha256(data).hexdigest(),'source_guest':run(case),'slot':slot,'variants':{}}
 j['source_stack_paddr_hex']=data[stack+24:stack+32].hex()
 for name in (before,after):
  dest=out/(which+('same' if name==before else 'change'))
  dest.write_bytes(b'untouched sentinel');dest.chmod(0o755)
  r=subprocess.run([a.editor,'--set-interpreter',name,'--output',dest,case],capture_output=True,timeout=20)
  j['variants'][name.hex()]={'status':r.returncode,'err':r.stderr.decode(errors='replace').strip(),
    'guest':None if r.returncode else run(dest),'original_equal':dest.read_bytes()==data,'sentinel':dest.read_bytes()==b'untouched sentinel'}
  if r.returncode==0:
   target=dest.read_bytes()
   t_off=word('Q',target,interp+8);t_size=word('Q',target,interp+32)
   v=j['variants'][name.hex()]
   v.update(target_sha256=hashlib.sha256(target).hexdigest(),offset=t_off,size=t_size,
            path_hex=target[t_off:t_off+t_size].hex(),stack_paddr_hex=target[stack+24:stack+32].hex())
   assert v['path_hex']==(name+b'\0').hex() and v['guest']==0 and j['source_guest']==0
   assert (v['stack_paddr_hex']==j['source_stack_paddr_hex'])==(which=='separate-body' or name==before)
  else: raise AssertionError(r.stderr)
 assert case.read_bytes()==data
 report[which]=j
print(json.dumps(report,indent=2))
