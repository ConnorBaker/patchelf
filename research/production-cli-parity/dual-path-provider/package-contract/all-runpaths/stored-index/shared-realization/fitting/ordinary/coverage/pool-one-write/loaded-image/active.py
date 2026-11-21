"""Enroll a single original ELF STT_OBJECT as an independent reader of the chosen path index."""
import struct
def active(src,lane):
    b=bytearray(src)
    sh=struct.unpack_from('<Q',b,40)[0]; stride,count=struct.unpack_from('<HH',b,58)
    rows=[struct.unpack_from('<IIQQQQIIQQ',b,sh+i*stride) for i in range(count)]
    ix,=[i for i,r in enumerate(rows) if r[1]==6]
    d=rows[ix]
    idx,=[p+8 for p in range(d[4],d[4]+d[5],16) if struct.unpack_from('<Q',b,p)[0] in (15,29)]
    tab,=[r for r in rows if r[1]==2]
    sym=next(i for i in range(tab[4],tab[4]+tab[5],tab[9]) if b[i+4]&15==4)
    struct.pack_into('<BBHQQ',b,sym+4,1,0,ix,d[3]+idx-d[4]+lane,1)
    return b


if __name__ == '__main__':
    from pathlib import Path
    import sys
    source, low, high = map(Path, sys.argv[1:])
    for target, lane in [(low, 0), (high, 7)]:
        target.write_bytes(active(source.read_bytes(), lane))
