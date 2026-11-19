"""Construct the terminal-NUL control from the hash-pinned ELF64 research fixture."""
from pathlib import Path
import hashlib,struct,sys
source,output=map(Path,sys.argv[1:])
a=bytearray(source.read_bytes())
assert hashlib.sha256(a).hexdigest()=='2c292df6895e183723625e3d5622e5aab34df0a57d94269330a7c4ff087e655b'
ph,sh=struct.unpack_from('<QQ',a,32)
rw,ro,dyn=ph+56,ph+7*56,ph+2*56
assert struct.unpack_from('<II',a,ro)==(1,4)
assert struct.unpack_from('<II',a,rw)==(1,6)
assert struct.unpack_from('<I',a,dyn)==(2,)
old,va,pa,fs,ms=struct.unpack_from('<5Q',a,ro+8)
# Extend only the beginning of the R LOAD. Preserve its affine mapping and end.
extra=256
struct.pack_into('<5Q',a,ro+8,old-extra,va-extra,pa-extra,fs+extra,ms+extra)
section=sh+4*64
old_va,old_pool,old_size=struct.unpack_from('<3Q',a,section+16)
start=old-172
stop=rw+8+2
assert start+old_size < old and a[stop]==0
width=stop+1-start
a[start:start+old_size]=a[old_pool:old_pool+old_size]
new_va=va-(old-start)
struct.pack_into('<3Q',a,section+16,new_va,start,width)
off,=struct.unpack_from('<Q',a,dyn+8)
size,=struct.unpack_from('<Q',a,dyn+32)
for at in range(off,off+size,16):
 tag,value=struct.unpack_from('<QQ',a,at)
 if tag==5:
  assert value==old_va
  struct.pack_into('<Q',a,at+8,new_va)
 if tag==10:
  assert value==old_size
  struct.pack_into('<Q',a,at+8,width)
output.write_bytes(a)
