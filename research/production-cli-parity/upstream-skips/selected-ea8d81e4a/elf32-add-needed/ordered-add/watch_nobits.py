from controls import src,word,read,compact,place,rw
from pathlib import Path
import struct
out=bytearray(src); sym=0x618+10*16
struct.pack_into('<II',out,sym+4,rw+0xa8,1)
struct.pack_into('<H',out,sym+14,19)
for suf,bs in (('',out),('.compact',compact(out)),('.placed',place(out))):Path('nobits'+suf).write_bytes(bs)
