"""Construct a bounded two-LOAD ELF64LE path placement with an unchanged program table origin."""
from pathlib import Path
import argparse
import struct
from roles import path_slots

def headers(b):
    ph,sh=struct.unpack_from('<QQ',b,32)
    ps,pn,ss,sn=struct.unpack_from('<HHHH',b,54)
    assert ps==56 and ss==64
    return ph,sh,[list(struct.unpack_from('<II6Q',b,ph+i*ps)) for i in range(pn)],[list(struct.unpack_from('<II4QII2Q',b,sh+i*ss)) for i in range(sn)]
def construct(source,text,tag):
    raw=source.read_bytes()
    assert raw[:6]==b'\x7fELF\x02\x01' and tag in [15,29]
    ph,sh,p,s=headers(raw)
    (rx,rw)=[r for r in p if r[0]==1]
    assert rx[1]==5 and rw[1]==6 and rx[5]==rx[6] and not rx[2] and not rx[3]
    cut=rw[2]
    delta=max(rx[7],rw[7],65536)
    assert delta>0 and not delta&(delta-1) and ph+len(p)*56<=cut<=sh
    dy,=[r for r in p if r[0]==2]
    entries=[(off,*struct.unpack_from('<QQ',raw,off)) for off in range(dy[2],dy[2]+dy[5],16)]
    entries=entries[:next(i for i,(_,key,_) in enumerate(entries) if key==0)]
    single=lambda t:next(v for _,key,v in entries if key==t)
    oldva,oldsz=single(5),single(10)
    assert len([e for e in entries if e[1] in (15,29)])==1
    num,= [i for i,h in enumerate(s) if h[1]==3 and h[3]==oldva and h[5]==oldsz and h[2]&2]
    pool=s[num];oldoff=pool[4]; clean=bytearray(raw[oldoff:oldoff+oldsz]); writable,slots=path_slots(raw,s,num,entries,p)
    for i in writable:clean[i]=0
    for _,i,j,value in slots:assert clean[i:j]==value+b'\0'
    data=clean+text+b'\0'
    assert rx[2]+rx[5]<=cut and oldoff+oldsz<=rx[5] and len(data)<=delta
    end=cut+len(data)
    assert all(end <= rw[3]//page*page for page in [4096,16384,65536]),'rounded RW mapping would overlap new dynstr'
    assert all(r[2]>=cut or r[2]+r[5]<=cut for r in p)
    assert all(h[1]==8 or h[4]>=cut or h[4]+h[5]<=cut for h in s)
    assert all(delta % max(h[8],1)==0 for h in s if h[4]>=cut)
    assert all(delta % max(r[7],1)==0 for r in p if r[2]>=cut)
    dst=bytearray(raw[:cut]+bytes(delta)+raw[cut:]); dst[cut:end]=data
    for i in writable:dst[oldoff+i]=0
    def moved(x):return x+(delta if x>=cut else 0)
    for off,key,value in entries:
        if key in (15,29):struct.pack_into('<QQ',dst,moved(off),tag,oldsz)
        if key==5:struct.pack_into('<Q',dst,moved(off)+8,cut)
        if key==10:struct.pack_into('<Q',dst,moved(off)+8,len(data))
    for h in s:
        if h[1] not in (2,11): continue
        assert h[9]==24
        for off in range(h[4],h[4]+h[5],24):
            idx,val=struct.unpack_from('<HQ',raw,off+6)
            if idx==num:
                assert val>=oldva and val<=oldva+oldsz
                struct.pack_into('<Q',dst,moved(off)+8,cut+val-oldva)
    for i,r in enumerate(p):
        r[2]=moved(r[2])
        if r is rx:r[5]=r[6]=end
        struct.pack_into('<II6Q',dst,ph+56*i,*r)
    for i,h in enumerate(s):
        h[4]=moved(h[4])
        if i==num:h[3],h[4],h[5]=cut,cut,len(data)
        struct.pack_into('<II4QII2Q',dst,sh+delta+i*64,*h)
    struct.pack_into('<Q',dst,40,sh+delta)
    return bytes(dst)
if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('source',type=Path);q.add_argument('destination',type=Path);q.add_argument('request');q.add_argument('--force',action='store_true');args=q.parse_args()
    out=construct(args.source,args.request.encode(),15 if args.force else 29)
    args.destination.write_bytes(out);args.destination.chmod(0o755)
