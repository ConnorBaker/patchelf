from pathlib import Path
import struct
from compact import compact
from place import place
src=Path('inputs/ordinary').read_bytes()
def word(a,i,x):struct.pack_into('<I',a,i,x)
def read(a,i):return struct.unpack_from('<I',a,i)[0]
d=read(src,32)+17*40; nd=52+6*32; active=0x490; rw=0x8002490
out=bytearray(src);out+=src[active:active+160];word(out,d+16,len(src));Path('different').write_bytes(out)
word(out,len(src)+4,9);Path('different-meaning').write_bytes(out)
out=bytearray(src);word(out,52+4*32+24,4);Path('readonly').write_bytes(out)
out=bytearray(src);struct.pack_into('<8I',out,52+10*32,1,0x520,rw+0x90,rw+0x90,1,1,4,4096);Path('shadow').write_bytes(out)
out=bytearray(src);word(out,0x538,0);Path('no-anchor').write_bytes(out)
out=bytearray(src);word(out,d+20,168);Path('longer-section').write_bytes(out)
out=bytearray(src);word(out,nd+16,168);word(out,nd+20,168);Path('longer-program').write_bytes(out)
out=bytearray(Path('ordinary.placed').read_bytes());do=read(out,d+16);extent=read(out,d+20)
out[do:do+extent-8]=out[do+8:do+extent]
Path('spare').write_bytes(out)
word(out,do+extent-4,17);Path('dormant').write_bytes(out)
out=bytearray(src); c=read(src,32)+23*40;word(out,c+8,2);word(out,c+12,rw+0xa8)
sym=0x618+10*16; struct.pack_into('<II',out,sym+4,rw+0xa8,1);struct.pack_into('<H',out,sym+14,23)
Path('watch').write_bytes(out);Path('watch.compact').write_bytes(compact(out));Path('watch.placed').write_bytes(place(out))
