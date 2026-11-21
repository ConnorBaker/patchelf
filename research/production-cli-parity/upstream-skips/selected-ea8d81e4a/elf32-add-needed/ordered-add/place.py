"""Select original ELF32 headers, anchors and contents for the matched LLD layout."""
import struct
from pathlib import Path

def place(data):
    b=bytearray(data); u=lambda fmt,i:struct.unpack_from("<"+fmt,b,i)
    h=u("HHIIIIIHHHHHH",16); seen=[]
    ph=[list(u("8I",h[4]+i*h[8])) for i in range(h[9])]
    sh=[list(u("10I",h[5]+i*h[10])) for i in range(h[11])]
    one=lambda xs: next(iter(xs)) if len(xs)==1 else (_ for _ in ()).throw(ValueError(xs))
    def string(scope,i):
        k=scope.index(0,i)
        return scope[i:k]
    def buf(t):return bytes(b[t[4]:t[4]+t[5]])
    names=buf(sh[h[12]]); ids={string(names,s[0]):i for i,s in enumerate(sh)}
    d=sh[ids[b'.dynamic']]; pool=sh[d[6]]; rows=[u('II',j) for j in range(d[4],d[4]+d[5],8)]
    assert rows[-1]==(0,0) and all(k for k,v in rows[:-1])
    rw=one([p for p in ph if p[0]==1 and p[1]==d[4] and p[2]==d[3] and p[6]==6])
    ro=one([p for p in ph if p[0]==1 and p[1]<=pool[4] and pool[4]+pool[5]<=p[1]+p[4] and p[6]==4])
    dp=one([p for p in ph if p[0]==2]); relro=one([p for p in ph if p[0]==0x6474e552])
    assert dp[1:6]==[d[4],d[3],d[3],d[5],d[5]] and relro[1:6]==rw[1:6] and rw[1]%4096>=8
    pooloff=len(b); newpool=buf(pool)+b'libfoo.so\0'; b+=newpool
    newaddr=ro[2]+pooloff-ro[1]; assert (pooloff+len(newpool)-1)//4096==(ro[1]+ro[4]-1)//4096
    ro[5]=ro[4]=len(b)-ro[1]
    oldaddr=d[3]; newdyn=oldaddr-8; oldoff=d[4]; delta=((len(b)+rw[7]-1)//rw[7])*rw[7]
    beg=rw[1]//4096*4096; stop=rw[1]+rw[4]; image=b[beg:stop]
    b+=bytes(delta+beg-len(b)); b+=image
    gotva=one([v for k,v in rows if k==3]); got=sh[ids[b'.got.plt']]
    assert got[3]==gotva and u('I',got[4])[0]==oldaddr
    struct.pack_into('<I',b,got[4],newdyn)
    for x in sh:
        if x[1] in (2,11):
            syms=buf(x); strings=buf(sh[x[6]])
            for i in range(0,len(syms),16):
                name,val,size,info,_,owner=struct.unpack_from('<IIIBBH',syms,i)
                if owner==ids[b'.dynamic']:
                    assert val==oldaddr and size==0 and (info&15==3 or string(strings,name)==b'_DYNAMIC')
                    struct.pack_into('<I',b,x[4]+i+4,newdyn)
        if x[1]!=8 and x is not d and x[5] and oldoff<=x[4]<stop:
            assert x[4]+x[5]<=stop
            x[4]+=delta
    for r in (rw,relro,dp):
        r[1]+=delta-8;r[2]-=8;r[3]-=8;r[4]+=8;r[5]+=8
    d[3]=newdyn;d[4]+=delta-8;d[5]+=8
    isz=pool[5];pool[3]=newaddr;pool[4]=pooloff;pool[5]=len(newpool)
    outrows=[(1,isz)]+[(k,newaddr if k==5 else len(newpool) if k==10 else v) for k,v in rows]
    for i,r in enumerate(outrows):struct.pack_into('<II',b,d[4]+8*i,*r)
    for base,stride,fmt,rs in [(h[4],h[8],'8I',ph),(h[5],h[10],'10I',sh)]:
        for i,r in enumerate(rs):struct.pack_into('<'+fmt,b,base+stride*i,*r)
    return bytes(b)

if __name__=='__main__':
    for name in ['ordinary','large']:
        Path(name+'.placed').write_bytes(place(Path('inputs',name).read_bytes()))
