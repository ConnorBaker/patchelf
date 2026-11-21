"""Compare the literal i386 program headers and their visible payloads."""
import hashlib,json,struct
from pathlib import Path
def rows(path):
    bs=Path(path).read_bytes()
    assert bs[:6]==b"\x7fELF\x01\x01"
    ph=struct.unpack_from("<I",bs,28)[0]
    stride,count=struct.unpack_from("<HH",bs,42)
    result=[]
    for i in range(count):
        kind,off,_,_,size,_,flags,align=struct.unpack_from("<8I",bs,ph+i*stride)
        payload=bs[off:off+size]
        assert len(payload)==size
        result.append((kind,off,size,flags,align,payload))
    return result

def record(x):
    k,off,n,flags,align,p=x
    return dict(kind=hex(k),offset=off,size=n,flags=flags,alignment=align,sha256=hashlib.sha256(p).hexdigest(),
                bytes=p.hex() if n<=68 else None)

def notes(payload):
    records=[];pos=0
    while pos<len(payload):
        if pos+12>len(payload):return None
        ns,ds,kind=struct.unpack_from("<III",payload,pos)
        namepos=pos+12;descpos=(namepos+ns+3)//4*4;end=(descpos+ds+3)//4*4
        if end>len(payload):return None
        records.append(dict(kind=kind,name=payload[namepos:namepos+ns].hex(),desc=payload[descpos:descpos+ds].hex()))
        pos=end
    return records

def main():
    old=rows("source.elf")
    profile={x[0] for x in old if x[0] not in {0,1,2,3,6,0x6474e552}}
    ans={}
    for name in ("actual-main.elf","upstream.elf","different-mode.elf"):
        new=rows(name)
        pos=[dict(i=i,old=record(o),emitted=record(new[i]) if i<len(new) else None,
                  equal=i<len(new) and new[i][-1]==o[-1]) for i,o in enumerate(old) if o[0] in profile]
        groups=[]
        for k in sorted(profile | {x[0] for x in new if x[0] not in {0,1,2,3,6,0x6474e552}}):
            a=[(i,x) for i,x in enumerate(old) if x[0]==k];b=[(i,x) for i,x in enumerate(new) if x[0]==k]
            groups.append(dict(kind=hex(k), original=[(i,record(x)) for i,x in a], emitted=[(i,record(x)) for i,x in b],
                               equal=[x[-1] for _,x in a]==[x[-1] for _,x in b]))
        oldnotes=[notes(x[-1]) for x in old if x[0]==4]
        pieces=[x[-1] for x in new if x[0]==4]
        newnotes=[notes(b) for b in pieces]
        assert all(r is not None for r in oldnotes+newnotes)
        ans[name]=dict(ordinals=pos,by_kind=groups,old_notes=oldnotes,new_notes=newnotes,
            same_record_sequence=sum(oldnotes,[])==sum(newnotes,[]))
        if len(pieces)==2:
            a,b=pieces;short=a[:-16];tail=a[-16:]+b
            assert short+tail==a+b and notes(short) is None
            ans[name]["same_concatenation_with_short_first_record_fails"]=True
    print(json.dumps(ans,indent=2))
if __name__=="__main__":main()
