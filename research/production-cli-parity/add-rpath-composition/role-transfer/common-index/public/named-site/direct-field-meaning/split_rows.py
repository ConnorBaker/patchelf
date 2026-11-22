"""A GNU DSO with its mapped DYNAMIC spanning two nonadjacent file origins."""
import struct

def build(original, cut=32):
    b=bytearray(original)
    ph=lambda i:64+i*56
    unpack=lambda i:struct.unpack_from("<IIQQQQQQ",b,ph(i))
    assert [unpack(i)[0] for i in range(6)]==[1,1,2,0x6474e550,0x6474e551,0x6474e552]
    _,flags,off,addr,_,size,_,align=unpack(2)
    old=original[off:off+size]
    a=0x40000-cut; c=0x60000; va=0x40000
    b.extend(bytes(c+4096-len(b)))
    b[a:a+size]=old
    b[c:c+len(old)-cut]=old[cut:]
    put=lambda i,*row:struct.pack_into("<IIQQQQQQ",b,ph(i),*row)
    put(2,2,6,a,va-cut,va-cut,size,size,align)
    put(3,1,6,a,va-cut,va-cut,size,size,65536)
    put(4,1,6,c+4095,va+4095,va+4095,1,1,65536)
    shoff=struct.unpack_from("<Q",b,40)[0]
    count=struct.unpack_from("<H",b,60)[0]
    sh,=[shoff+i*64 for i in range(count) if struct.unpack_from("<I",b,shoff+i*64+4)[0]==6]
    struct.pack_into("<QQ",b,sh+16,va-cut,a)
    return b
