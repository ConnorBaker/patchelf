import struct
from pathlib import Path
def word(b,p):return struct.unpack_from('<I',b,p)[0]
def put(b,p,v):struct.pack_into('<I',b,p,v)
def controls(src):
    ph,sh=word(src,28),word(src,32)
    ps,pn,ss,sn=struct.unpack_from('<4H',src,42)
    p,=[ph+i*ps for i in range(pn) if word(src,ph+i*ps)==2]
    s,=[sh+i*ss for i in range(sn) if word(src,sh+i*ss+4)==6]
    o,a,n=word(src,p+4),word(src,p+8),word(src,p+16)
    assert n==200 and src[o+n-8:o+n+16]==bytes(24)
    tail=o+n
    inherit=bytearray(src);inherit[tail+8]=0x5a
    nz=bytearray(src);nz[tail]=0x5a
    watched=bytearray(src)
    # GNU_STACK originally has 0 file bytes. Give it a physical 8-byte payload in the proposed cell.
    z,=[ph+i*ps for i in range(pn) if word(src,ph+i*ps)==0x6474e551]
    for i,v in [(4,tail),(8,a+n),(16,8),(20,8)]:put(watched,z+i,v)
    owned=bytearray(src)
    # Move the previously nonallocated .comment range to the free interval (no original section overlaps).
    idx=27
    h=sh+idx*ss
    for i,v in [(16,tail),(20,8)]:put(owned,h+i,v)
    back=bytearray(src)
    load,=[ph+i*ps for i in range(pn) if word(src,ph+i*ps)==1 and word(src,ph+i*ps+4)<=o and o<word(src,ph+i*ps+4)+word(src,ph+i*ps+16) and word(src,ph+i*ps+8)+o-word(src,ph+i*ps+4)==a]
    put(back,load+16,tail-word(src,load+4)) # physical bytes remain, but selected LOAD file size ends after old NULL
    return {'after':inherit,'nonzero':nz,'owner':owned,'watch':watched,'unbacked':back}
if __name__=='__main__':
    for k,v in controls(Path('original').read_bytes()).items():Path(k).write_bytes(v)
