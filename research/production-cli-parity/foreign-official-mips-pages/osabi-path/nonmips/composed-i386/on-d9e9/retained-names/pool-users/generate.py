from pathlib import Path
import struct,sys
def case(source,kind):
    b=bytearray(source); rd=lambda p:struct.unpack_from('<I',b,p)[0]
    put=lambda p,x:struct.pack_into('<I',b,p,x)
    base=0x8061000
    # Spare non-LOAD program rows now declare adjacent, ordered read-only LOADs.
    # Their joint pool begins with a real zero byte followed by a view of the ELF header.
    extra=(len(b)+4095)//4096*4096
    b.extend(bytes(extra+4096-len(b)))
    for i,off,va in [(5,extra,base-4096),(6,0,base)]:
        struct.pack_into('<8I',b,52+32*i,1,off,va,va,4096,4096,4,4096)
    assert b[extra+4095]==0
    origin=base-1
    sh=rd(32); dyn=0x544; dynstr=0x224
    sec=sh+7*40
    old=b[dynstr:dynstr+rd(sec+20)]
    shift=dynstr+1
    def inc(p):
        if rd(p):put(p,rd(p)+shift)
    for p in range(0x1d4,0x224,16):inc(p)
    for p in (0x278+4,0x288+8,dyn+4): inc(p)
    put(dyn+9*8+4,origin)
    put(dyn+11*8+4,len(old)+shift)
    struct.pack_into('<II',b,dyn+13*8,15,old.index(b'.6\x00')+shift)
    # Keep zero at index 0 and all active declaration/hash/name indices in bounds.
    linked=bytes([0])+bytes(b[:dynstr])+old
    struct.pack_into('<III',b,sec+12,origin,len(b),len(linked))
    b.extend(linked)
    if kind in ('weak','indexed'):
        put(0x1d4+2*16,2)
    if kind=='indexed':
        # GNU hash starts at ordinal 4. Relocate ordinal 2 in the SysV hash.
        addr=0x18c; n,nsym=struct.unpack_from('<II',b,addr)
        assert (n,nsym)==(3,5) and rd(0x1b4+4)==4
        buckets=[0]*n; chains=[0]*nsym
        for ordinal in range(1,nsym):
            off=rd(0x1d4+16*ordinal)
            name=linked[off:linked.index(0,off)]
            h=0
            for c in name:
                h=(h<<4)+c; g=h&0xf0000000; h=(h^(g>>24))&~g
            pos=h%n
            chains[ordinal]=buckets[pos];buckets[pos]=ordinal
        struct.pack_into('<8I',b,addr+8,*(buckets+chains))
    if kind=='aux':put(0x288+8,2)
    if kind=='file':put(0x278+4,2)
    return b
if __name__=='__main__':
    t=Path(sys.argv[1])
    for k in ['unused','weak','indexed','aux','file']:
        p=t/k;p.write_bytes(case((t/'original').read_bytes(),k));p.chmod(0o755)
