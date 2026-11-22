import ctypes as c,struct,sys,json
from pathlib import Path
p=Path(sys.argv[1]);h=c.CDLL(str(p));f=h.note_bytes
class DI(c.Structure):_fields_=[('name',c.c_char_p),('base',c.c_void_p),('symbol',c.c_char_p),('address',c.c_void_p)]
info=DI();assert c.CDLL(None).dladdr(c.cast(f,c.c_void_p),c.byref(info))==1
b=p.read_bytes();off=struct.unpack_from('<Q',b,32)[0];st,n=struct.unpack_from('<HH',b,54)
print(json.dumps([c.string_at(info.base+va,sz).hex() for i in range(n) for ty,flags,pos,va,_,sz,_,_ in [struct.unpack_from('<II6Q',b,off+i*st)] if ty==4]))
