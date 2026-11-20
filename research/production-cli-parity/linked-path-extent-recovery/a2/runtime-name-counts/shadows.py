"""Retain a false nominal hash, then elect the real GNU hash via one later PT_LOAD."""
from pathlib import Path
import struct
def generate(out):
    b=bytearray((out/'exports-gnu-untyped.so').read_bytes())
    ph,sh=struct.unpack_from('<QQ',b,32)
    sections=[(s,struct.unpack_from('<IIQQQQIIQQ',b,s)) for s in range(sh,sh+64*struct.unpack_from('<H',b,60)[0],64)]
    hs,h=next(e for e in sections if e[1][1]==0x6ffffff6)
    _,dy=next(e for e in sections if e[1][1]==6)
    raw=h[4]; n=h[5]; va=0x40000+raw; off=0x20000+raw
    b.extend(bytes(0x23000-len(b)))
    b[off:off+n]=b[raw:raw+n]
    b[off+16:off+24]=bytes(8)
    struct.pack_into('<QQ',b,hs+16,va,off)
    for r in range(dy[4],dy[4]+dy[5],16):
        if struct.unpack_from('<Q',b,r)[0]==0x6ffffef5:struct.pack_into('<Q',b,r+8,va)
    assert struct.unpack_from('<I',b,ph+3*56)[0]==0x6474e551
    struct.pack_into('<IIQQQQQQ',b,ph+3*56,1,4,off,va,va,n,n,65536)
    for name,dist,later in [('nominal',0x900,0x20900),('shadow',0x900,0x900),('split',0x1100,0x1100)]:
        c=b.copy()
        struct.pack_into('<IIQQQQQQ',c,ph+4*56,1,4,later,0x40000+dist,0x40000+dist,1,1,65536)
        (out/('hash-'+name+'.so')).write_bytes(c)
if __name__=='__main__':
    generate(Path.cwd())
