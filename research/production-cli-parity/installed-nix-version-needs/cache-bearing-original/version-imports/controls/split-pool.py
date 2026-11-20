import struct
import sys
from pathlib import Path
src=Path(sys.argv[1]).read_bytes()
out=bytearray(src)
shoff=struct.unpack_from('<Q',out,40)[0]
stride=struct.unpack_from('<H',out,58)[0]
assert out[4:6]==bytes([2,1]) and stride==64
def field(index, off):
    return struct.unpack_from('<I',out,shoff + stride*index + off)[0]
assert field(2,4)==0x6ffffffe and field(2,40)==4 and field(4,4)==field(37,4)==3
site=shoff + stride*2 + 40
struct.pack_into('<I',out,site,37)
assert sum(x!=y for x,y in zip(src,out))==1
Path(sys.argv[2]).write_bytes(out)
print(f"single changed byte at {site}, section2.sh_link 4 -> 37")
