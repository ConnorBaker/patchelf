"""Read the active path, provider, and first/last bytes of the original 512-byte LOAD tail."""
import ctypes as c
import json
from pathlib import Path
import struct
import sys
p=Path(sys.argv[1]).resolve()
b=p.read_bytes();ph=struct.unpack_from("<Q",b,32)[0];count=struct.unpack_from("<H",b,56)[0]
load=next(r for i in range(count) if (r:=struct.unpack_from("<II6Q",b,ph+56*i))[0:2]==(1,6))
class Map(c.Structure):_fields_=[("base",c.c_void_p),("name",c.c_char_p),("dynamic",c.c_void_p)]
class Dyn(c.Structure):_fields_=[("tag",c.c_int64),("val",c.c_uint64)]
ds=c.CDLL(str(p));lib=c.CDLL(None);out=c.c_void_p()
lib.dlinfo.argtypes=[c.c_void_p,c.c_int,c.POINTER(c.c_void_p)]
assert lib.dlinfo(ds._handle,2,c.byref(out))==0
m=Map.from_address(out.value);rows=[]
for i in range(256):
    r=Dyn.from_address(m.dynamic+16*i)
    if r.tag==0:break
    rows.append((r.tag,r.val))
else:raise AssertionError("unterminated dynamic table")
pool=next(v for k,v in rows if k==5);pool=pool if pool>=m.base else m.base+pool
paths=[c.string_at(pool+v).decode() for k,v in rows if k in (15,29)]
print(json.dumps([ds.answer(),paths,*[c.c_uint8.from_address(m.base+load[3]+i-load[2]).value for i in (67245,67756)]]))
