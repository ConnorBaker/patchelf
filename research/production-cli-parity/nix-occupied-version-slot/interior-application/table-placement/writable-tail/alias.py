from pathlib import Path
import struct,sys
source=Path(sys.argv[1]);dst=Path(sys.argv[2])
b=bytearray(source.read_bytes())
def addr(fmt,i):return struct.unpack_from(fmt,b,i)[0]
off=addr('<Q',32); stride=addr('<H',54); n=addr('<H',56)
p,=[off+i*stride for i in range(n) if addr('<I',off+i*stride)==0x600000fb]
old,=[i for i in range(len(b)-5) if b[i:i+5]==b'/old\0']
programs=[struct.unpack_from('<IIQQQQQQ',b,off+i*stride) for i in range(n)]
dynamic,=[v for v in programs if v[0]==2]
word,=[dynamic[2]+16*i+8 for i,(tag,_) in enumerate(struct.iter_unpack('<QQ',b[dynamic[2]:dynamic[2]+dynamic[5]])) if tag==10]
for name,pos in [('retained-letter',old),('unchanged-terminator',old+4),('changed-dynamic-value',word),('same-dynamic-high',word+7)]:
    load,=[v for v in programs if v[0]==1 and v[2]<=pos<v[2]+v[5]]
    va=load[3]+pos-load[2]
    v=b.copy()
    struct.pack_into('<QQQQQQ',v,p+8,pos,va,va,1,1,1)
    (dst/name).write_bytes(v)
