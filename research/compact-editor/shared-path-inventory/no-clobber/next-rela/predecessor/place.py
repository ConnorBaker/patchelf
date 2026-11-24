"""ELF64/AArch64 comparison for the role-indexed predecessor placement."""
import struct

def place(src, name, force=False, check_objects=True):
    assert src[:6] == b'\x7fELF\x02\x01' and (name is None or b'\0' not in name)
    def read(fmt, at): return struct.unpack_from('<'+fmt,src,at)
    assert read('HH',16) == (3,183)
    ph,sh = read('QQ',32); pe,pn,se,sn,shstr = read('5H',54)
    sections = [read('II4QII2Q',sh+i*se) for i in range(sn)]
    programs = [read('II6Q',ph+i*pe) for i in range(pn)]
    def only(rows):
        item, = rows
        return item
    sym_i,sym = only((i,s) for i,s in enumerate(sections) if s[1]==11)
    pool_i = sym[6]; pool = sections[pool_i]
    dyn = only(s for s in sections if s[1]==6)
    assert pool[5] and src[pool[4]]==src[pool[4]+pool[5]-1]==0
    assert pool[1]==3 and dyn[6]==pool_i and dyn[9]==16 and sym[9]==24
    load_i,load = only((i,p) for i,p in enumerate(programs) if p[:2]==(1,5) and p[2:5]==(0,0,0))
    assert load[5]==load[6] and all(s[3]==s[4] and s[4]+s[5]<=load[5] for s in [sym,pool])
    # This profile has no independent program overlay on the proposed pool/dynsym writes.
    dag=[]
    for a in range(dyn[4],dyn[4]+dyn[5],16):
        t,v = read('QQ',a)
        if t==0: break
        dag.append((t,v,a))
    def tag(t): return only((v,a) for k,v,a in dag if k==t)
    assert tag(5)[0]==pool[3] and tag(6)[0]==sym[3] and tag(10)[0]==pool[5]
    # Explicit, closed tag profile. Other ABIs/tags can have additional string users.
    names={1,14,15,29}
    assert all(t in names|{2,3,4,5,6,7,8,9,10,11,12,13,17,18,19,20,21,23,24,25,26,27,28,30,
               0x6ffffef5,0x6ffffff0,0x6ffffff9,0x6ffffffb,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff}
               for t,v,a in dag)
    old_tag,idx,path_at=only((t,v,a) for t,v,a in dag if t in (15,29))
    old=src[pool[4]+idx:src.index(0,pool[4]+idx,pool[4]+pool[5])]
    if name is None: return old
    if old==name and old_tag==(15 if force else 29): return src
    prefix=b'\0'+name+b'\0'
    # The suffix between this new spelling and the old section can remain physically unchanged.
    objects=[]
    for s in (s for s in sections if s[1] in (2,11)):
        for a in range(s[4],s[4]+s[5],24):
            _,info,_,owner,val,size=read('IBBHQQ',a)
            if info%16==1 and owner and size and val<load[6]:
                assert val+size<=load[6]
                objects.append((val,val+size))
    start=pool[4]-len(prefix)
    if check_objects:
        for a,z in sorted(objects,reverse=True):
            lo,hi=max(a,start),min(z,start+len(prefix))
            if lo<hi and src[lo:hi]!=prefix[lo-start:hi-start]:
                start=a-len(prefix)
    delta=pool[4]-start
    assert start>=max(sh+se*sn if sh<pool[4] else 0,ph+pn*pe,64)
    def overlap(a,n,b,m): return n>0 and m>0 and max(a,b)<min(a+n,b+m)
    owners=[i for i,s in enumerate(sections) if s[1]!=8 and overlap(start,delta,s[4],s[5])]
    assert owners in ([],[sym_i]), 'another predecessor owner'
    assert not any(p[0]!=1 and overlap(start,delta,p[2],p[5]) for p in programs)
    b=bytearray(src)
    def put(fmt,at,*xs): struct.pack_into('<'+fmt,b,at,*xs)
    def move(i,pos): put('QQ',sh+i*se+16,pos,pos)
    active=sym[4]
    if owners:
        active=(load[5]+sym[8]-1)//sym[8]*sym[8]
        end=active+sym[5]
        assert end<=0x1000 and not any(src[active:end])
        assert not any(s[1]!=8 and overlap(active,sym[5],s[4],s[5]) for s in sections)
        assert not any(i!=load_i and overlap(active,sym[5],p[2],p[5]) for i,p in enumerate(programs))
        b[active:end]=src[sym[4]:sym[4]+sym[5]]
        move(sym_i,active); put('Q',tag(6)[1]+8,active)
        put('QQ',ph+load_i*pe+32,end,end)
    move(pool_i,start); put('Q',sh+pool_i*se+32,pool[5]+delta)
    put('Q',tag(5)[1]+8,start); put('Q',tag(10)[1]+8,pool[5]+delta)
    others=[]
    def shift(offset, width, value):
        assert value<pool[5] and b'\0' in src[pool[4]+value:pool[4]+pool[5]]
        put(width,offset,value+delta if value else 0)
        others.append(value)
    for t,v,a in dag:
        if t in names and a!=path_at: shift(a+8,'Q',v)
    for a in range(0,sym[5],24):
        shift(active+a,'I',read('I',sym[4]+a)[0])
    for s in sections:
        if s[1] in (0x6ffffffd,0x6ffffffe):
            assert s[6]==pool_i
            p=s[4]
            for k in range(s[7]):
                if s[1]==0x6ffffffe:
                    v,n,lib,aux,step=read('HHIII',p);shift(p+4,'I',lib)
                    at=p+aux
                    for _ in range(n):
                        ix,nxt=read('II',at+8);shift(at+8,'I',ix);at+=nxt
                else:
                    v,_,_,n,_,aux,step=read('4H3I',p);at=p+aux
                    for _ in range(n):
                        ix,nxt=read('II',at);shift(at,'I',ix);at+=nxt
                assert v==1 and (step>0)==(k+1<s[7])
                p+=step
        if s[6]==pool_i: assert s[1] in (6,11,0x6ffffffd,0x6ffffffe)
    for s in (s for s in sections if s[1] in (2,11)):
        for rel in range(0,s[5],24):
            a=s[4]+rel; _,info,_,owner,val,size=read('IBBHQQ',a)
            if info%16==3 and owner in (pool_i,sym_i):
                assert val==sections[owner][3]
                put('Q',(active if s[1]==11 else s[4])+rel+8,start if owner==pool_i else active)
            elif owner==sym_i and (info%16 != 3) and active!=sym[3]:
                assert start<=val and val+size<=pool[3]+pool[5], 'defined value requires an owner'
                put('H',(active if s[1]==11 else s[4])+rel+6,pool_i)
    put('QQ',path_at,15 if force else 29,1)
    b[start:start+len(prefix)]=prefix
    stop=pool[4]+idx+len(old)
    if not any(src.index(0,pool[4]+i,pool[4]+pool[5])==stop for i in others):
        b[pool[4]+idx:stop]=b'X'*len(old)
    if check_objects and any(b[a:z]!=src[a:z] for a,z in objects):
        raise ValueError('changed declared original object')
    assert b[start]==b[pool[4]+pool[5]-1]==0
    return bytes(b)
