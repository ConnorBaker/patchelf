from pathlib import Path
import struct
from place import place

def compact(source):
    b=bytearray(source)
    raw=lambda fmt,i:struct.unpack_from('<'+fmt,b,i)
    get=lambda i:raw('I',i)[0]
    put=lambda i,v:struct.pack_into('<I',b,i,v)
    ph=[get(28)+i*32 for i in range(raw('H',44)[0])]
    sh=[get(32)+i*40 for i in range(raw('H',48)[0])]
    one=lambda xs: xs[0] if len(xs)==1 else (_ for _ in ()).throw(ValueError(xs))
    d=one([s for s in sh if get(s+4)==6]);dp=one([p for p in ph if get(p)==2]);pool=sh[get(d+24)]
    old=get(d+12);off=get(d+16);ds=get(d+20); po=get(pool+16);ps=get(pool+20)
    rw=one([p for p in ph if get(p)==1 and get(p+4)==off]);ro=one([p for p in ph if get(p)==1 and get(p+4)==0])
    rr=one([p for p in ph if get(p)==0x6474e552]); assert get(rw+16)==get(rr+16)
    strings=b[po:po+ps]+b'libfoo.so\0';filepool=len(b); vp=get(ro+8)+filepool; b+=strings
    put(ro+16,len(b));put(ro+20,len(b))
    b+=bytes((-len(b))%4);pos=len(b);va=old+pos-off
    oldRows=[raw('II',off+j)for j in range(0,ds,8)]; assert oldRows[-1]==(0,0)
    for k,v in [(1,ps)]+oldRows:b+=struct.pack('<II',k,vp if k==5 else len(strings) if k==10 else v)
    stop=len(b);assert stop-off<=get(rw+20)
    put(rw+16,stop-off);put(rr+16,stop-off)
    for p in [dp+4,d+16]:put(p,pos)
    for p in [dp+8,dp+12,d+12]: put(p,va)
    for p in [dp+16,dp+20,d+20]:put(p,ds+8)
    for p,val in [(pool+12,vp),(pool+16,filepool),(pool+20,len(strings))]:put(p,val)
    gotaddr=one([v for k,v in oldRows if k==3]);got=one([s for s in sh if get(s+12)==gotaddr]);put(get(got+16),va)
    for s in sh:
        if get(s+4) in (2,11):
            for at in range(get(s+16),get(s+16)+get(s+20),16):
                if raw('H',at+14)[0]==sh.index(d):
                    assert get(at+4)==old;put(at+4,va)
    # Partition the synthetic RELRO NOBITS section after the newly occupied subextent.
    nb=one([s for s in sh if get(s+4)==8 and old<get(s+12)<va]);end=get(nb+12)+get(nb+20)
    assert end>=va+ds+8
    put(nb+12,va+ds+8);put(nb+16,stop);put(nb+20,end-va-ds-8)
    return b
for n in ['ordinary','large']:
    src=Path('inputs',n).read_bytes();Path(n+'.compact').write_bytes(compact(src));Path(n+'.compact').chmod(0o755)
