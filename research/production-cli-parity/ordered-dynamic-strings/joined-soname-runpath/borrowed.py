"""Elect a program or section reader at changed, equal or neighboring size bytes."""
import argparse
import hashlib
import json
import struct
import subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for arg in ('source','prior','editor','work'):
    p.add_argument('--'+arg,type=Path,required=True)
a=p.parse_args();a.work.mkdir()
def u(b,p): return struct.unpack_from('<Q',b,p)[0]
def put(b,p,n):struct.pack_into('<Q',b,p,n)
def sha(b):return hashlib.sha256(b).hexdigest()
def coords(b):
    ph=u(b,32);sh=u(b,40)
    ps=range(ph,ph+56*struct.unpack_from('<H',b,56)[0],56)
    ss=range(sh,sh+64*struct.unpack_from('<H',b,60)[0],64)
    return (next(p for p in ps if struct.unpack_from('<I',b,p)[0]==2),
        next(p for p in ss if struct.unpack_from('<I',b,p+4)[0]==6),
        next(p for p in ps if struct.unpack_from('<I',b,p)[0]==0x600000e1),sh+18*64)
original=a.source.read_bytes();pd,sd,os,sec=coords(original)
records={}
for kind in ['ph','sh']:
 for name,at,count in [('filesz',pd+32,8),('memsz',pd+40,8),('file-high',pd+33,7),
      ('mem-high',pd+41,7),('before',pd+31,1),('shsize',sd+32,8),('sh-high',sd+33,7)]:
    b=bytearray(original)
    if kind=='ph':
        for i in (8,16,24):put(b,os+i,at)
        put(b,os+32,count);put(b,os+40,count)
    else:
        put(b,sec+24,at);put(b,sec+32,count)
    src=a.work/f'{kind}-{name}';src.write_bytes(b)
    key=src.name
    records[key]={}
    for op,path in [('stored','libc.so.6'),('new','$ORIGIN/../lib/pkgs')]:
      attempts=[]
      for exe in [a.prior,a.editor]:
        dst=a.work/(key+op+str(len(attempts)));dst.write_bytes(b'sentinel')
        r=subprocess.run([exe,'--set-rpath',path,'--output',dst,src],capture_output=True)
        data=dst.read_bytes()
        if r.returncode:
            assert data==b'sentinel'
            observed=None
        else:
            ep,es,eo,esc=coords(data)
            pos=u(data,(eo+8 if kind=='ph' else esc+24));observed=data[pos:pos+count].hex()
        attempts.append(dict(status=r.returncode,stderr=r.stderr.decode().strip(),original=b[at:at+count].hex(),observed=observed,output=sha(data)))
        assert src.read_bytes()==b
      records[key][op]=attempts
      if not attempts[1]['status']:
          assert attempts[1]['original']==attempts[1]['observed'],(key,op)
print(json.dumps(dict(source=sha(original),prior=sha(a.prior.read_bytes()),editor=sha(a.editor.read_bytes()),results=records),indent=2))
