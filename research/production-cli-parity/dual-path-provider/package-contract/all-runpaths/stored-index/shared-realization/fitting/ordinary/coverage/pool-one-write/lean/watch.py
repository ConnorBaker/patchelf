import struct

def watch(src, delta):
    u = lambda pos, fmt: struct.unpack_from("<"+fmt, src, pos)
    sh, = u(40, "Q")
    ss, sn = u(58, "HH")
    rows = [u(sh+i*ss, "IIQQQQIIQQ") for i in range(sn)]
    dx, = [i for i,r in enumerate(rows) if r[1]==6]
    dyn = rows[dx]
    sym, = [r for r in rows if r[1]==2]
    last = next(i for i in range(dyn[5]//16) if u(dyn[4]+16*i, "Q")[0]==0)-1
    assert u(dyn[4]+last*16,"Q")[0]==5
    # Replace one local FILE entry by a local OBJECT; preserve symbol ordinal and name.
    off = next(p for p in range(sym[4],sym[4]+sym[5],24) if u(p+4,"B")[0]==4)
    out = bytearray(src)
    struct.pack_into("<BBHQQ", out, off+4, 1, 0, dx, dyn[3]+16*last+8+delta, 1)
    return bytes(out)

def shadow(src):
    out=bytearray(src)
    ph,=struct.unpack_from('<Q',src,32)
    ps,=struct.unpack_from('<H',src,54)
    loads=[struct.unpack_from('<IIQQQQQQ',src,ph+i*ps) for i in range(4)]
    assert [p[0] for p in loads]==[1,1,2,0x6474e550]
    # A preexisting RW LOAD owns the 4K dynamic page, until a later RX LOAD grows.
    assert loads[2][2] == 0x1fbb8 and loads[0][5]==0x1b71c
    out[ph+3*ps:ph+4*ps]=src[ph:ph+ps]
    struct.pack_into("<QQ",out,ph+3*ps+32,0x1b91c,0x1b91c)
    struct.pack_into('<IIQQQQQQ',out,ph,1,6,0x1f000,0x1c000,0x1c000,0x1000,0x1000,0x1000)
    struct.pack_into('<QQ',out,ph+2*ps+16,0x1cbb8,0x1cbb8)
    return bytes(out)

def ordered_shadow(src):
    out=bytearray(src)
    ph,=struct.unpack_from('<Q',src,32)
    ps,=struct.unpack_from('<H',src,54)
    old=[struct.unpack_from('<IIQQQQQQ',src,ph+i*ps) for i in range(6)]
    # Earliest map keeps the actual PHT, symbol and relocation data at their former VAs.
    def load(flags, offset, address, size):
        return (1, flags, offset, address, address, size, size, 4096)
    dynamic=list(old[2]); dynamic[3:5]=[0x1cbb8,0x1cbb8]
    rows=[load(7,0,0,0x1a000),load(6,0x1b000,0x18000,0x5000),
          load(5,0x19000,0x19000,0x291c),old[1],dynamic,old[5]]
    for i,r in enumerate(rows): struct.pack_into('<IIQQQQQQ',out,ph+i*ps,*r)
    return bytes(out)

def absent(src, spare):
    out=bytearray(src)
    sh,=struct.unpack_from('<Q',src,40); ph,=struct.unpack_from('<Q',src,32)
    ss,sn=struct.unpack_from('<HH',src,58); ps,pn=struct.unpack_from('<HH',src,54)
    sec,= [sh+i*ss for i in range(sn) if struct.unpack_from('<I',src,sh+i*ss+4)[0]==6]
    seg,= [ph+i*ps for i in range(pn) if struct.unpack_from('<I',src,ph+i*ps)[0]==2]
    off,size=struct.unpack_from('<QQ',src,sec+24)
    tags=[struct.unpack_from('<Q',src,off+i*16)[0] for i in range(size//16)]
    ix,=[i for i,t in enumerate(tags) if t in (15,29)]
    struct.pack_into('<QQ',out,off+ix*16,24,0)
    if not spare:
        size=(tags.index(0)+1)*16
        struct.pack_into('<Q',out,sec+32,size)
        struct.pack_into('<QQ',out,seg+32,size,size)
    return bytes(out)
