"""Place the exported two-byte object on equivalent existing version-need data."""
from pathlib import Path
import struct,sys
target,out=map(Path,sys.argv[1:])
b=bytearray(target.read_bytes())
sh,=struct.unpack_from('<Q',b,40);w,n=struct.unpack_from('<HH',b,58)
ss=[struct.unpack_from('<II4QII2Q',b,sh+i*w) for i in range(n)]
j,=[i for i,s in enumerate(ss) if s[1]==0x6ffffffe]
s=ss[j];at=s[4];pool=ss[s[6]]
_,num,_,first,_=struct.unpack_from('<HHIII',b,at)
aux=at+first
for i in range(num):
    _,_,index,name,nxt=struct.unpack_from('<IHHII',b,aux)
    start=pool[4]+name
    if b[start:b.index(0,start)]==b'VERS_1':break
    aux+=nxt
else:raise ValueError('missing version')
address=s[3]+aux+6-s[4]
for sym in ss:
    if sym[1] not in [2,11]:continue
    names=ss[sym[6]]
    for k in range(sym[5]//sym[9]):
        pos=sym[4]+k*sym[9];name,=struct.unpack_from('<I',b,pos)
        start=names[4]+name
        if b[start:b.index(0,start)]!=b'second_need':continue
        assert b[pos+4]==0x11 and struct.unpack_from('<Q',b,pos+16)[0]==2
        struct.pack_into('<HQ',b,pos+6,j,address)
with out.open('xb') as f:f.write(b)
print(f'object now at {address:#x} in section {j}, value {index}')
