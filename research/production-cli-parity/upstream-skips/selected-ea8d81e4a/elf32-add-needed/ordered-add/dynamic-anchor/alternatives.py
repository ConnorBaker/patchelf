import struct
from pathlib import Path
def layout(b):
    u=lambda i: struct.unpack_from('<I',b,i)[0]
    h=lambda i: struct.unpack_from('<H',b,i)[0]
    ph=[u(28)+32*i for i in range(h(44))]
    sh=[u(32)+40*i for i in range(h(48))]
    d=next(s for s in sh if u(s+4)==6); dp=next(p for p in ph if u(p)==2)
    ro=next(p for p in ph if u(p)==1 and u(p+4)==0)
    return u,ro,dp,d,sh[u(d+24)]
def derive():
    src=bytearray(Path('client').read_bytes()); compact=bytearray(Path('compact').read_bytes())
    u,ro,dp,d,pool=layout(src); v,_,_,dc,sp=layout(compact)
    pos=u(d+16); length=u(d+20); cp=v(dc+16); n=v(dc+20)//8
    rows=[struct.unpack_from('<II',compact,cp+i*8) for i in range(n)]
    assert rows[0][0]==1 and rows[1][0]==1 and rows[-1]==(0,0)
    def encode(rows):return b''.join(struct.pack('<II',*p) for p in rows)
    # The compact representation leaves the original table as a distinct inactive span.
    # Mirror all rows except DT_DEBUG there. The active tables still have DT_DEBUG.
    shadow=bytearray(compact); shadow[pos:pos+length]=encode([r for r in rows if r[0]!=21])
    assert len(shadow)==len(compact)
    Path('mirror').write_bytes(shadow)
    # Secondary profile for consumers allowing one hash representation: use GNU_HASH only.
    # Keep program/section DYNAMIC, its GOT[0] and all statically resolved clients in place.
    fixed=bytearray(src); fixed+=compact[len(src):len(src)+v(sp+20)]
    put=lambda b,i,val:struct.pack_into('<I',b,i,val)
    for i in (16,20):put(fixed,ro+i,len(fixed))
    for i in (12,16,20):put(fixed,pool+i,v(sp+i))
    packed=encode([r for r in rows if r[0]!=4]);assert len(packed)==length
    fixed[pos:pos+length]=packed
    Path('gnu-only').write_bytes(fixed)
    # Reciprocal control retains the gABI DT_HASH and drops the GNU extension.
    alternate=encode([r for r in rows if r[0]!=0x6ffffef5]);assert len(alternate)==length
    fixed[pos:pos+length]=alternate
    Path('sysv-only').write_bytes(fixed)
if __name__=='__main__':derive()
