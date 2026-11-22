"""Source-only forecast for the fixture family with a unique backed DYNAMIC, pool and path."""
import struct

def predict(original,requested,force,with_entry):
    unpack=lambda fmt,off:struct.unpack_from("<"+fmt,original,off)
    assert original[:6]==b"\x7fELF\x02\x01" and unpack("HH",16)==(3,183)
    pc,phoff,shoff=unpack("QQQ",24)
    phsize,phnum,shsize,shnum=unpack("HHHH",54)
    ph=[unpack("IIQQQQQQ",phoff+i*phsize) for i in range(phnum)]
    sh=[unpack("IIQQQQIIQQ",shoff+i*shsize) for i in range(shnum)]
    [load]=[p for p in ph if p[0]==1]
    [runtime]=[p for p in ph if p[0]==2]
    [dyn]=[s for s in sh if s[1]==6]
    [sym]=[s for s in sh if s[1]==11]
    assert (dyn[4],dyn[5])==(runtime[2],runtime[5]) and sym[6]==dyn[6]
    pool=sh[dyn[6]]
    def file(va,n):
        assert load[3]<=va<=va+n<=load[3]+load[5]
        return va-load[3]+load[2]
    assert file(pool[3],pool[5])==pool[4]
    names=original[pool[4]:pool[4]+pool[5]]
    rows=[]
    for p in range(dyn[4],dyn[4]+dyn[5],16):
        tag,index=unpack("QQ",p)
        if tag==0:break
        rows.append((tag,index,p))
    assert {t for t,_,_ in rows}<={1,4,5,6,10,11,14,15,16,29,0x6ffffef5}
    assert [i for t,i,_ in rows if t==5]==[pool[3]]
    [(oldtag,old,word)]=[r for r in rows if r[0] in (15,29)]
    [k]=[i for i in range(len(names)) if names[i:].startswith(requested+b"\0")]
    assert k!=old and old<len(names)
    kept={pool[4]}
    def keep_name(i):
        assert i<len(names)
        kept.update(range(pool[4]+i,pool[4]+names.index(0,i)+1))
    for t,i,_ in rows:
        if t in [1,14]:keep_name(i)
    keep_name(k)
    for p in range(sym[4],sym[4]+sym[5],sym[9]):
        i,=unpack("I",p)
        if i:keep_name(i)
    code=file(pc,20)
    adrp,loadop,ubfx,mov,svc=unpack("IIIII",code)
    shift=(ubfx>>16)&63
    assert (adrp,mov,svc)==(0x90000001,0xd2800ba8,0xd4000001)
    assert loadop&0xffc003ff==0x39400020 and shift<8 and ubfx==0x53000000|(shift<<16)|(shift<<10)
    operand=file(pc//4096*4096+((loadop>>10)&4095),1)
    if with_entry:kept.update([*range(code,code+20),operand])
    result=bytearray(original)
    struct.pack_into("<QQ",result,word,15 if force else 29,k)
    for i in range(old,names.index(0,old)):
        pos=pool[4]+i
        if pos not in kept:result[pos]=ord("X")
    return bytes(result),shift,operand
