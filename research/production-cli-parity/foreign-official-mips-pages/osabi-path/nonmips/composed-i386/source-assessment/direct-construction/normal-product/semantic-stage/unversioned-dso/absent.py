import struct
from pathlib import Path
old=Path('libconsumer.so').read_bytes()
pht=struct.unpack_from('<I',old,28)[0]
width,count=struct.unpack_from('<HH',old,42)
dyn,=[struct.unpack_from('<8I',old,pht+i*width) for i in range(count) if struct.unpack_from('<I',old,pht+i*width)[0]==2]
off,length=dyn[1],dyn[4]
assert struct.unpack_from('<I',old,off)[0]==29 and old[off+length-8:off+length]==bytes(8)
data=bytearray(old);data[off:off+length]=old[off+8:off+length]+bytes(8)
Path('absent.so').write_bytes(data)
