"""Finite layout witness for the installed AArch64 swapped-PLT controls."""
from pathlib import Path
import hashlib,struct
H=lambda x:hashlib.sha256(x).hexdigest()
SIZES={'1e4aa55f66d8df5e95a192e303f9ece7f045964c91cac6b36e5f775041c3f24b',
       'b1cce7492eb792a947b1c47dee8b951e225dab9a8ac7a6d59ff705b3428be95e'}
def cover(src):
    assert H(src) in SIZES
    buf=bytearray(src)
    h=struct.unpack_from('<16sHHIQQQIHHHHHH',src); phoff,shoff=h[5:7]
    ph=[list(struct.unpack_from('<II6Q',src,phoff+56*i)) for i in range(h[10])]
    sh=[list(struct.unpack_from('<IIQQQQIIQQ',src,shoff+64*i)) for i in range(h[12])]
    rx,rw=[p for p in ph if p[0]==1];dyn,=[p for p in ph if p[0]==2];relro,=[p for p in ph if p[0]==0x6474e552]
    actual,=[s for s in sh if s[1]==6];pool=sh[actual[6]]
    assert actual[3:6]==[dyn[3],dyn[2],dyn[5]] and pool[1]==3 and rw[2:5]==relro[2:5]
    words=list(struct.iter_unpack('<QQ',src[dyn[2]:dyn[2]+dyn[5]]))
    assert words[-1]==(0,0) and all(tag not in (0,15,29) for tag,_ in words[:-1])
    oldpool=src[pool[4]:pool[4]+pool[5]];text=b'$ORIGIN/lib\0'
    assert text not in oldpool and b'\0\0' not in oldpool and dict(words)[5]==pool[3]
    olddyn=dyn[3];start=rx[2]+rx[5];newpool=oldpool+text
    assert rx[5]==rx[6] and len(oldpool)==dict(words)[10]
    nbytes=(len(words)+1)*16; low=rw[2]-nbytes; dest=rw[3]-nbytes
    assert low%8==0 and start+len(newpool)<=low
    for a,z in [(start,start+len(newpool)),(low,low+nbytes)]:
        assert z<=len(src) and not any(src[a:z])
        assert all(s[1]==8 or not s[5] or s[4]+s[5]<=a or z<=s[4] for s in sh)
    buf[start:start+len(newpool)]=newpool
    refs={5:rx[3]+rx[5],10:len(newpool)};entries=[(t,refs.get(t,w)) for t,w in words[:-1]]+[(29,len(oldpool)),(0,0)]
    buf[low:low+nbytes]=b''.join(struct.pack('<QQ',*pair) for pair in entries)
    assert dict(entries)[23]==dict(words)[23] and refs[5]==start
    old_pool_va=pool[3];pool[3:6]=[refs[5],start,len(newpool)];actual[3:6]=[dest,low,nbytes]
    rx[5]+=len(newpool);rx[6]+=len(newpool)
    for p in (rw,relro):
        p[2]-=nbytes;p[3]-=nbytes;p[4]-=nbytes;p[5]+=nbytes;p[6]+=nbytes
    dyn[2:7]=[low,dest,dest,nbytes,nbytes]
    for i,p in enumerate(ph):struct.pack_into('<II6Q',buf,phoff+56*i,*p)
    for i,s in enumerate(sh):struct.pack_into('<IIQQQQIIQQ',buf,shoff+64*i,*s)
    syms,=[s for s in sh if s[1]==2];strings=sh[syms[6]];sym_changes=[];got=None
    for i in range(syms[4],syms[4]+syms[5],24):
        ix,info,_,owner,val,_=struct.unpack_from('<IBBHQQ',src,i)
        name=src[strings[4]+ix:src.index(0,strings[4]+ix)]
        want=None
        if info%16==3 and sh[owner] is pool:assert val==old_pool_va;want=refs[5]
        if info%16==3 and sh[owner] is actual:assert val==olddyn;want=dest
        if name==b'_DYNAMIC':assert val==olddyn;want=dest
        if name==b'_GLOBAL_OFFSET_TABLE_':got=rw[2]+val-rw[3]
        if want is not None:struct.pack_into('<Q',buf,i+8,want);sym_changes.append([i+8,val,want])
    assert len(sym_changes)==3 and struct.unpack_from('<Q',src,got)==(olddyn,)
    struct.pack_into('<Q',buf,got,dest)
    return bytes(buf),dict(pool=[start,len(newpool)],dynamic=[low,dest,nbytes],got=got,symbols=sym_changes,
                           live_dynamic=len(words)-1,old_pool=len(oldpool),jmprel=dict(entries)[23])
