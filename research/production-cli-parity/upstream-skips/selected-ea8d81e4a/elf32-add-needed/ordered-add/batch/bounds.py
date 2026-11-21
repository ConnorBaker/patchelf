import struct, sys
from pathlib import Path
source, dest = map(Path, sys.argv[1:])
dest.mkdir(exist_ok=True)
for name, size in [('below',0x9e7), ('exact',0x9e8)]:
    b=bytearray(source.read_bytes())
    off=struct.unpack_from('<I',b,28)[0]
    stride,count=struct.unpack_from('<HH',b,42)
    entries=[]
    for i in range(count):
        p=off+stride*i
        kind,pos=struct.unpack_from('<II',b,p)
        if kind in (1,0x6474e552) and pos==0x490:
            assert struct.unpack_from('<I',b,p+20)[0]==0xb70
            entries.append(kind)
            struct.pack_into('<I',b,p+20,size)
    assert sorted(entries)==[1,0x6474e552]
    (dest/name).write_bytes(b)
