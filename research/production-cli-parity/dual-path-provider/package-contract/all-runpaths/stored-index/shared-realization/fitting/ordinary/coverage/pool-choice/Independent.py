"""Independently inspect the two genuine little-endian ELF64 package outputs."""
import ctypes,os,struct,sys
from pathlib import Path
def sections(b):
    off=struct.unpack_from('<Q',b,40)[0]; size,n,si=struct.unpack_from('<HHH',b,58)
    ss=[struct.unpack_from('<IIQQQQIIQQ',b,off+i*size) for i in range(n)]
    return [(b[ss[si][4]+s[0]:].split(b'\0',1)[0],s) for s in ss]
def observe(path):
    b=path.read_bytes();ss=sections(b);s=dict(ss);pool=s[b'.dynstr'];p=b[pool[4]:pool[4]+pool[5]]
    d=s[b'.dynamic'];rows=[]
    for i in range(d[4],d[4]+d[5],16):
        tag,val=struct.unpack_from('<QQ',b,i)
        if not tag:break
        rows.append((tag,val))
    ph=struct.unpack_from('<Q',b,32)[0];stride,n=struct.unpack_from('<HH',b,54)
    segs=[struct.unpack_from('<IIQQQQQQ',b,ph+i*stride) for i in range(n)]
    def backed(va):
        return next(off+va-addr for typ,flags,off,addr,_,size,_,_ in segs if typ==1 and addr<=va<addr+size)
    dynamic,=[seg for seg in segs if seg[0]==2];mr=[]
    for i in range(0,dynamic[5],16):
        tag,val=struct.unpack_from('<QQ',b,backed(dynamic[3]+i))
        if not tag:break
        mr.append((tag,val))
    mp=b[backed(dict(mr)[5]):][:dict(mr)[10]]
    def read(rs,p):return [(t,p[v:].split(b'\0',1)[0]) for t,v in rs if t in (1,14,15,29)]
    assert read(mr,mp)==read(rows,p)
    i=[i for i,(_,h) in enumerate(ss) if h is pool][0]
    st=s[b'.symtab'];sym=[struct.unpack_from('<IBBHQQ',b,o) for o in range(st[4],st[4]+st[5],st[9])]
    owned=[(x[3],x[4]-pool[3]) for x in sym if x[1]&15==3 and x[3]==i]
    return pool,segs,read(rows,p),owned,s
def audit(old,new):
    ob=old.read_bytes();nb=new.read_bytes();a,ph,names,owners,ss=observe(old);b,ph2,ns,owners2,s2=observe(new)
    assert [(t,n) for t,n in names if t not in [15,29]]==[(t,n) for t,n in ns if t not in [15,29]]
    assert [(t,n) for t,n in ns if t in [15,29]]==[(15,b'$ORIGIN/../lib')]
    assert owners==owners2 and owners and len(ob)==len(nb)
    for name in ss:
        h=ss[name];newh=s2[name]
        if name in [b'.dynstr',b'.dynamic',b'.symtab'] or h[1]==8:continue
        assert ob[h[4]:h[4]+h[5]]==nb[newh[4]:newh[4]+newh[5]],name
    print('pool',a[4],a[5],'=>',b[4],b[5],'; unchanged-count declared owners',owners2,'; linked and mapped',ns)
if __name__=='__main__':
    old,new=map(Path,sys.argv[1:]);audit(old,new)
    so=ctypes.CDLL(str(new.resolve()),mode=os.RTLD_NOW|os.RTLD_LOCAL)
    if hasattr(so,'ZSTD_versionNumber'):
        assert so.ZSTD_versionNumber()==10507
        assert all(ctypes.c_int.in_dll(so,key).value==0 for key in ["g_debuglevel","g_ZSTD_threading_useless_symbol"])
        inp=b'conda relocated real payload'*16; out=ctypes.create_string_buffer(2048); z=so.ZSTD_compress(out,2048,inp,len(inp),3)
        data=ctypes.create_string_buffer(len(inp));assert so.ZSTD_decompress(data,len(data),out,z)==len(inp) and data.raw==inp
        print('ZSTD_versionNumber 10507; compression round trip')
    else:
        so.zlibVersion.restype=ctypes.c_char_p; assert so.zlibVersion()==b'1.3.2';assert so.crc32(0,b'123456789',9)&0xffffffff==0xcbf43926
        print('zlibVersion 1.3.2 and CRC32')
    assert str(new.resolve()) in Path('/proc/self/maps').read_text()
