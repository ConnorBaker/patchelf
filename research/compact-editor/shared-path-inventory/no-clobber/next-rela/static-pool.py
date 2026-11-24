"""Fixed ELF64LE GNU DSO comparison. Read input and emit into a separate file."""
from pathlib import Path
import struct
import sys

def grow(b, path, mode="links"):
    def rd(fmt, pos): return struct.unpack_from('<'+fmt, b, pos)
    ph, sh = rd('QQ', 32)
    pe,pn,se,sn,shnames = rd('5H',54)
    s = [rd('II4QII2Q',sh+i*se) for i in range(sn)]
    def name(i, off):
        p = s[i][4]+off
        return b[p:b.index(0,p,s[i][4]+s[i][5])]
    ix={name(shnames,r[0]):i for i,r in enumerate(s)}
    dy, sy, ds, st, dt=map(ix.get,[b'.dynsym',b'.symtab',b'.dynstr',b'.strtab',b'.dynamic'])
    assert s[dy][6]==s[dt][6]==ds and s[sy][6]==st and s[st][2]==0
    if mode=="grow-writable":
        out=bytearray(b)
        q,l=next((ph+j*pe,rd('II6Q',ph+j*pe)) for j in range(pn) if rd('II',ph+j*pe)==(1,6))
        extent=s[st][4]+s[st][5]-l[2]
        assert l[5]<l[6]<extent
        struct.pack_into('<QQ',out,q+32,extent,extent)
        return bytes(out)
    original=b[s[st][4]:s[st][4]+s[st][5]]
    out=bytearray(b)
    def put(fmt, pos, *values):struct.pack_into('<'+fmt,out,pos,*values)
    def hdr(i, offset, fmt, *values):put(fmt,sh+se*i+offset,*values)
    for p in range(s[dy][4],s[dy][4]+s[dy][5],24):
        word=name(ds,rd('I',p)[0])
        put('I',p,original.index(word+b'\0'))
    data=original+path+b'\0'
    pp,load=next((ph+j*pe,rd('II6Q',ph+j*pe)) for j in range(pn) if rd('I',ph+j*pe)[0]==1)
    assert load[1:5]==(5,0,0,0) and load[5]==load[6]
    dest=load[5]; end=dest+len(data)
    assert end<4096 and not any(b[dest:end])
    assert all(r[1]==8 or r[5]==0 or r[4]>=end or r[4]+r[5]<=dest for r in s)
    out[dest:end]=data
    out[s[st][4]:s[st][4]+s[st][5]]=b'Z'*s[st][5]
    put('QQ',pp+32,end,end)
    hdr(st,8,'QQQQ',2,dest,dest,len(data))
    for i in (dy,dt):hdr(i,40,'I',st)
    for p in range(s[dt][4],s[dt][4]+s[dt][5],16):
        tag,val=rd('QQ',p)
        if tag==0:break
        if tag==15:put('QQ',p,29,len(original))
        elif tag==5:put('Q',p+8,dest)
        elif tag==10:put('Q',p+8,len(data))
        else:assert tag in {12,13,25,27,26,28,0x6ffffef5,6,11,3,2,20,23,7,8,9,0x6ffffff9}
    # Move static section symbols with the new allocated string table.
    for p in range(s[sy][4],s[sy][4]+s[sy][5],24):
        _,info,_,sec,value,_=rd('IBBHQQ',p)
        if sec==st:
            assert info%16==3 and value==0
            put('Q',p+8,dest)
    if mode=="swap-names":
        hdr(ds,0,'I',s[st][0]);hdr(st,0,'I',s[ds][0])
    else:
        assert mode=="links"
    return bytes(out)
if __name__=='__main__':
    src,out=map(Path,sys.argv[1:3])
    assert src.resolve()!=out.resolve()
    out.write_bytes(grow(src.read_bytes(),sys.argv[3].encode(),*sys.argv[4:]))
