"""Give a real local symbol five file and memory bytes of the old RUNPATH spelling."""
import hashlib
import struct
import sys
from pathlib import Path

source, target = map(Path,sys.argv[1:])
b=bytearray(source.read_bytes())
assert hashlib.sha256(b).hexdigest()=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
base,=struct.unpack_from('<Q',b,40)
stride,num=struct.unpack_from('<HH',b,58)
ss=[struct.unpack_from('<IIQQQQIIQQ',b,base+i*stride) for i in range(num)]
sym,dyn,pool=ss[24],ss[19],ss[4]
assert (sym[1],dyn[1],pool[1],dyn[6])==(2,6,3,4)
slot=sym[4]+4*sym[9]
name,info,vis,owner,address,size=struct.unpack_from('<IBBHQQ',b,slot)
assert (info,vis,owner,address,size)==(3,0,4,pool[3],0)
index,=[n for tag,n in struct.iter_unpack('<QQ',b[dyn[4]:dyn[4]+dyn[5]]) if tag==15]
assert b[pool[4]+index:pool[4]+index+9]==b'$ORIGIN/\0'
struct.pack_into('<IBBHQQ',b,slot,name,1,vis,owner,pool[3]+index+3,5)
target.write_bytes(b)
