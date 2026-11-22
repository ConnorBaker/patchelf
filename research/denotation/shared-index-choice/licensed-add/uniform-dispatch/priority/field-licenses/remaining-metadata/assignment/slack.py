"""Read eight bytes after the active DT_NULL in the elected DYNAMIC by virtual address."""
import ctypes as C
import struct,sys
from pathlib import Path
p=Path(sys.argv[1]);b=p.read_bytes();base=struct.unpack_from('<Q',b,32)[0]
stride,n=struct.unpack_from('<HH',b,54)
ph=next(struct.unpack_from('<IIQQQQQQ',b,base+i*stride) for i in range(n)
        if struct.unpack_from('<I',b,base+i*stride)[0]==2)
pos=next(i for i in range(0,ph[5],16) if struct.unpack_from('<Q',b,ph[2]+i)[0]==0)+24
assert pos+8<=ph[5]
class DlInfo(C.Structure):
    _fields_=[('path',C.c_char_p),('base',C.c_void_p),('sym',C.c_char_p),('addr',C.c_void_p)]
h=C.CDLL(str(p.resolve()));info=DlInfo();f=C.CDLL(None).dladdr;f.argtypes=[C.c_void_p,C.POINTER(DlInfo)]
assert f(C.cast(h.value,C.c_void_p),C.byref(info)) and info.base
print(C.string_at(info.base+ph[3]+pos,8).hex())
