"""Change the first runtime VERNEED provider's first byte in an ELF64 little-endian file."""
from pathlib import Path
import struct
import sys

src, dest = map(Path, sys.argv[1:])
data = bytearray(src.read_bytes())
assert data[:6] == b'\x7fELF\x02\x01'
phoff, = struct.unpack_from('<Q', data, 32)
stride, count = struct.unpack_from('<HH', data, 54)
phdrs = [struct.unpack_from('<II6Q', data, phoff+i*stride) for i in range(count)]
def backing(va):
    offsets = {off+va-begin for tag,_,off,begin,_,size,_,_ in phdrs if tag == 1 and begin <= va < begin+size}
    assert len(offsets) == 1
    return offsets.pop()
table, = [p for p in phdrs if p[0] == 2]
tags = {}
for i in range(table[2], table[2]+table[5], 16):
    tag,val = struct.unpack_from('<QQ', data, i)
    if tag == 0:
        break
    tags[tag] = val
root = backing(tags[0x6ffffffe])
name, = struct.unpack_from('<I',data,root+4)
pos = backing(tags[5]+name)
text = bytes(data[pos:data.index(0,pos)])
assert len(text) > 1
data[pos] ^= 0x20
dest.write_bytes(data)
print(f'root={tags[0x6ffffffe]} providerIndex={name} changedByte={pos} original={text!r}')
