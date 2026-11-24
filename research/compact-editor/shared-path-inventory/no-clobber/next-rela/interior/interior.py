"""ELF64 little-endian DSO with adjoining active RELA and JMPREL owners and enough RX tail."""
from pathlib import Path
import struct
def grow(src, path):
    b=bytearray(src); data=path.encode()+b'\0'
    def rd(fmt,p):return struct.unpack_from('<'+fmt,src,p)
    def put(fmt,p,*vs):struct.pack_into('<'+fmt,b,p,*vs)
    ph,sh=rd('QQ',32);pe,pn,se,sn,names=rd('5H',54)
    ss=[rd('II4QII2Q',sh+se*i) for i in range(sn)]
    def name(r):
        p=ss[names][4]+r[0];return src[p:src.index(0,p)]
    sect={name(s):(i,s) for i,s in enumerate(ss)}
    si,s=sect[b'.dynstr'];ri,r=sect[b'.rela.dyn'];ji,j=sect[b'.rela.plt'];_,d=sect[b'.dynamic']
    assert s[4]==s[3] and r[4]==r[3] and j[4]==j[3] and s[4]+s[5]<=r[4] and r[4]+r[5]==j[4]
    assert len(data)<=j[5]
    lo=j[4];stop=lo+len(data)
    crossed=[i for i,n in enumerate(ss) if n[1]!=8 and n[5] and n[4]<stop and s[4]+s[5]<n[4]+n[5]]
    assert crossed==[ri,ji]
    pp,l=next((ph+i*pe,rd('II6Q',ph+i*pe)) for i in range(pn) if rd('II',ph+i*pe)==(1,5))
    assert l[2:5]==(0,0,0) and l[5]==l[6]
    ds=(l[5]+7)//8*8; dj=ds+r[5]; newend=dj+j[5]
    assert newend<=4096 and not any(src[ds:newend])
    assert all(n[1]==8 or not n[5] or n[4]>=newend or n[4]+n[5]<=ds for n in ss)
    tags=dict((t,p) for p in range(d[4],d[4]+d[5],16) for t,val in [rd('QQ',p)] if t)
    assert rd('Q',tags[7]+8)[0]==r[3] and rd('Q',tags[8]+8)[0]==r[5]
    assert rd('Q',tags[23]+8)[0]==j[3] and rd('Q',tags[2]+8)[0]==j[5]
    for index,section,dest,tag in [(ri,r,ds,7),(ji,j,dj,23)]:
        b[dest:dest+section[5]]=src[section[4]:section[4]+section[5]]
        put('QQ',sh+se*index+16,dest,dest);put('Q',tags[tag]+8,dest)
        for sy in (k for k in ss if k[1]==2):
            for p in range(sy[4],sy[4]+sy[5],24):
                _,info,_,owner,va,_=rd('IBBHQQ',p)
                if info%16==3 and owner==index:
                    assert va==section[3];put('Q',p+8,dest)
    b[lo:stop]=data
    put('Q',sh+se*si+32,stop-s[4]);put('Q',tags[10]+8,stop-s[4])
    put('QQ',tags[15],29,lo-s[4]);put('QQ',pp+32,newend,newend)
    assert b[s[4]]==b[stop-1]==0 and src[r[4]:r[4]+r[5]]==b[r[4]:r[4]+r[5]]
    return bytes(b)
if __name__=='__main__':
    import sys
    src,out=map(Path,sys.argv[1:3]);assert src.resolve()!=out.resolve()
    out.write_bytes(grow(src.read_bytes(),sys.argv[3]))
