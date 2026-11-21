from controls import read,word,rw,src
from pathlib import Path
import struct
# Same synthetic independent allocated PROGBITS object at successive addresses.
# Keep its nominal section/file data independent of the loaded byte.
low=rw+0xa4
stop=rw+3688-0x490
for n,addr in [('first',low),('last',stop-1),('end',stop),('before',low-1),('changed',rw+0xa8)]:
    b=bytearray(src); c=read(src,32)+23*40;word(b,c+8,2);word(b,c+12,addr)
    sym=0x618+10*16;struct.pack_into('<II',b,sym+4,addr,1);struct.pack_into('<H',b,sym+14,23)
    Path('boundary-'+n).write_bytes(b)
