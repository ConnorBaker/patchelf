"""String consumers elected on the little-endian GNU PIE fixtures used in the placement comparison."""
import struct

def path_slots(raw,sections,poolnum,entries,progs):
    pool=sections[poolnum]
    off,size=pool[4],pool[5]
    data=raw[off:off+size]
    paths=[value for _,key,value in entries if key in [15,29]]
    assert len(paths)==1
    slots=[]
    def require(role,index):
        stop=data.index(0,index)
        slots.append((role,index,stop+1,data[index:stop]))
    for _,key,value in entries:
        if key in (1,14,0x7fffffff,0x7ffffffd,0x6ffffefc,0x6ffffefb,0x6ffffefa):
            require('DYNAMIC '+hex(key),value)
    for idx,h in enumerate(sections):
        if h[6]!=poolnum:continue
        if h[1] in (2,11):
            assert h[9]==24
            for n in range(h[5]//24):require(f'sym:{idx}:{n}',struct.unpack_from('<I',raw,h[4]+n*24)[0])
        elif h[1]==0x6ffffffe:
            rec=h[4];end=rec+h[5]
            for n in range(h[7]):
                ver,cnt,file,aux,nxt=struct.unpack_from('<HHIII',raw,rec)
                assert ver==1 and rec+16<=end
                require(f'need:{idx}:{n}',file)
                a=rec+aux
                for j in range(cnt):
                    assert a+16<=end
                    name,delta=struct.unpack_from('<II',raw,a+8)
                    require(f'aux:{idx}:{n}:{j}',name)
                    a+=delta
                rec+=nxt
        else:assert h[1]==6,('unsupported linked reader',h[1])
    start=paths[0];end=data.index(0,start)
    physical=[]
    for h in progs:
        if h[0] not in (0,1) and h[5]:physical.append((h[2],h[2]+h[5]))
    for sh in sections:
        if sh[1] not in (2,11):continue
        for at in range(sh[4],sh[4]+sh[5],24):
            _,info,_,sec,va,n=struct.unpack_from('<IBBHQQ',raw,at)
            if not (info&15==1 and 0<sec<len(sections) and n):continue
            owner=sections[sec]
            if owner[1]!=8 and owner[3]<=va and va+n<=owner[3]+owner[5]:
                pos=owner[4]+va-owner[3];physical.append((pos,pos+n))
            for seg in progs:
                if seg[0]==1 and seg[3]<=va and va+n<=seg[3]+seg[5]:
                    pos=seg[2]+va-seg[3];physical.append((pos,pos+n))
    writable=[i for i in range(start,end) if not any(lo<=i<hi for _,lo,hi,_ in slots) and not any(a<=off+i<b for a,b in physical)]
    return writable,slots
