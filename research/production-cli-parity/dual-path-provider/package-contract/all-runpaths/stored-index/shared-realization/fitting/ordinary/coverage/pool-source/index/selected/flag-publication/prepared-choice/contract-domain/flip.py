"""Toggle DF_1_NODEFLIB in the unique file-backed PT_DYNAMIC on a registered output."""
from pathlib import Path
import struct
import sys

path, target = map(Path, sys.argv[1:])
data = bytearray(path.read_bytes())
assert data[:6] == b'\x7fELF\x02\x01'
phoff, = struct.unpack_from('<Q',data,32)
stride, n = struct.unpack_from('<HH',data,54)
rows = [struct.unpack_from('<IIQQQQQQ',data,phoff+i*stride) for i in range(n)]
dyn, = [r for r in rows if r[0]==2]
cells=[]
for pos in range(dyn[2],dyn[2]+dyn[5],16):
    tag,value=struct.unpack_from('<QQ',data,pos)
    if tag==0: break
    if tag==0x6ffffffb: cells.append((pos+8,value))
pos, old = cells[0]
assert len(cells)==1 and old == 1
data[pos+1] ^= 8
assert struct.unpack_from('<Q',data,pos)[0]==0x801
target.write_bytes(data)
print(f'{path} FLAGS_1 value at file {pos}, changed byte {pos+1}, 1 -> 2049')
