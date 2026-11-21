from pathlib import Path
import struct
source=Path('source').read_bytes()
def make(tag,origin):
    b=bytearray(source)
    sh=struct.unpack_from('<I',b,32)[0]
    stride,count=struct.unpack_from('<HH',b,46)
    rows=[struct.unpack_from('<10I',b,sh+i*stride) for i in range(count)]
    pool=next(h for h in rows if h[4]==0x224)
    old=b[pool[4]:pool[4]+pool[5]]
    shift=pool[4]-origin
    # Preserve all pre-existing symbol and VERNEED names under the new runtime origin.
    def plus(p):
        x=struct.unpack_from('<I',b,p)[0]
        if x: struct.pack_into('<I',b,p,x+shift)
    for h in rows:
        if h[1]==11:
            for at in range(h[4],h[4]+h[5],16):plus(at)
        if h[1]==0x6ffffffe:
            plus(h[4]+4)
            aux=struct.unpack_from('<I',b,h[4]+8)[0]
            plus(h[4]+aux+8)
    # The named pool has its own in-bounds backing. Both elect the same existing strings.
    pos=sh+rows.index(pool)*stride
    struct.pack_into('<III',b,pos+12,0x8048000+origin,len(b),len(old)+shift)
    b.extend(bytes(shift)+old)
    def row(i,k,v):
        struct.pack_into('<II',b,0x544+8*i,k,v)
    plus(0x544+4)
    row(9,5,0x8048000+origin)
    row(11,10,len(old)+shift)
    row(13,15,old.index(b'.6\0')+shift)
    # Keep VERSYM, insert optional name in first spare slot and follow with DT_NULL.
    row(24,tag,0)
    return b
for tag in [14,0x6ffffefb,0x7ffffffd]:
 for origin in [7,8]:
  Path(f'{tag}-{origin}').write_bytes(make(tag,origin))
