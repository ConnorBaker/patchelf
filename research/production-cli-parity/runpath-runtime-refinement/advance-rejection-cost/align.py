from pathlib import Path
import struct as s
b=bytearray(Path('base.so').read_bytes())
sh,=s.unpack_from('<Q',b,40)
stride,count=s.unpack_from('<HH',b,58)
d,=[sh+i*stride for i in range(count) if s.unpack_from('<I',b,sh+i*stride+4)[0]==6]
addr,offset=s.unpack_from('<QQ',b,d+16)
assert addr%65536==0 and offset%65536==0
s.pack_into('<Q',b,d+48,65536)
Path('many.so').write_bytes(b)
