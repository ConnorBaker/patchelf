"""Give one local symbol ownership of the eight bytes of DT_RPATH's value."""
import hashlib
from pathlib import Path
import struct
import sys

source, dest = map(Path,sys.argv[1:])
b = bytearray(source.read_bytes())
assert hashlib.sha256(b).hexdigest()=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
base, = struct.unpack_from('<Q',b,40)
stride, count = struct.unpack_from('<HH',b,58)
s = [struct.unpack_from('<IIQQQQIIQQ',b,base+i*stride) for i in range(count)]
tab, dyn, pool = s[24], s[19], s[4]
assert (tab[1],dyn[1],pool[1],dyn[6])==(2,6,3,4)
slot = tab[4]+4*tab[9]
name, info, vis, owner, addr, size = struct.unpack_from('<IBBHQQ',b,slot)
assert (info,vis,owner,addr,size)==(3,0,4,pool[3],0)
rows = list(struct.iter_unpack('<QQ',b[dyn[4]:dyn[4]+dyn[5]]))
j, = [i for i,(tag,_) in enumerate(rows) if tag==15]
assert (j, rows[j][1], dyn[4]+16*j+8)==(4,14774,1045256)
struct.pack_into('<IBBHQQ',b,slot,name,1,vis,19,dyn[3]+16*j+8,8)
assert hashlib.sha256(b).hexdigest()=='6ec561902e507bb8f78a5c47cf29e703235e4f2d7a09aa976a3c17478ae8d0e9'
dest.write_bytes(b)
