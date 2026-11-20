"""Read the fixed original path coordinate in the loaded DSO, including bytes after the NUL."""
import ctypes as C,json,struct,sys,os
from pathlib import Path
f=Path(sys.argv[1]).resolve()
d=C.CDLL(str(f)); dl=C.CDLL(None)
class DlInfo(C.Structure):_fields_=[('fname',C.c_char_p),('base',C.c_void_p),('sym',C.c_char_p),('saddr',C.c_void_p)]
dl.dladdr.argtypes=(C.c_void_p,C.POINTER(DlInfo));info=DlInfo()
assert dl.dladdr(C.cast(d.answer,C.c_void_p),C.byref(info)) and Path(os.fsdecode(info.fname)).samefile(f)
b=f.read_bytes();h=struct.unpack_from('<Q',b,40)[0];s=struct.unpack_from('<IIQQQQIIQQ',b,h+64*5)
# From the original independently elected path index 69; keep the observation fixed on outputs.
off=69;length=s[5]-off;assert s[1]==3 and s[3:6]==(2560,2560,156)
vaddr=s[3]+off
mem=C.string_at(info.base+vaddr,length)
print(json.dumps({'virtualAddress':vaddr,'length':length,'bytes':mem.hex(),'physicalEqual':mem==b[s[4]+off:s[4]+off+length],'providerReturns':[d.answer(),d.second_need()]}))
