from pathlib import Path
import struct
original=bytearray(Path('original.so').read_bytes())
phoff=struct.unpack_from('<Q',original,32)[0]
step,num=struct.unpack_from('<HH',original,54)
row,=[i for i in range(phoff,phoff+step*num,step) if struct.unpack_from('<IIQ',original,i)==(1,6,0xff030)]
assert struct.unpack_from('<QQ',original,row+32)==(0x1038,0x1068)
struct.pack_into('<Q',original,row+32,0x1068)
for name,data in [('backed-source.so',original),('backed-result.so',bytearray(Path('candidate.so').read_bytes()))]:
    assert data[0x10006c:0x100074]==b' (conda-'
    data[0x10006c:0x100074]=bytes(8)
    Path(name).write_bytes(data)
