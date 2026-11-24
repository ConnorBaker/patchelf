import struct
def transform(src, path=None, alias=False):
    def rd(fmt,p):return struct.unpack_from('<'+fmt,src,p)
    b=bytearray(src); put=lambda fmt,p,*vs:struct.pack_into('<'+fmt,b,p,*vs)
    ph,sh=rd('QQ',32); pe,pn,se,sn,ns=rd('5H',54)
    ss=[rd('II4QII2Q',sh+i*se) for i in range(sn)]
    nm=lambda s:src[ss[ns][4]+s[0]:src.index(0,ss[ns][4]+s[0])]
    named={nm(s):(i,s) for i,s in enumerate(ss)}
    si,st=named[b'.dynstr'];_,dyn=named[b'.dynamic']
    tags={t:a for a in range(dyn[4],dyn[4]+dyn[5],16) for t,val in [rd('QQ',a)] if t}
    ps=[rd('II6Q',ph+i*pe) for i in range(pn)]
    i,l=next((i,p) for i,p in enumerate(ps) if p[:2]==(1,5))
    assert l[2:5]==(0,0,0) and l[5]==l[6]
    end=l[5]
    place=end
    if path:
        payload=path+b'\0'
        assert not any(src[place:place+len(payload)])
        assert all(not s[5] or s[1]==8 or s[4]>=place+len(payload) or s[4]+s[5]<=place for s in ss)
        end=max(end,place+len(payload));b[place:place+len(payload)]=payload
        put('Q',sh+si*se+32,place+len(payload)-st[4]);put('Q',tags[10]+8,place+len(payload)-st[4])
        put('QQ',tags[15],29,place-st[4])
    if alias:
        # Use a new PHT beyond the submitted string. One new segment maps the ORIGINAL file page.
        phnew=(end+7)//8*8; size=pe*(pn+1)
        assert phnew+size<=4096 and not any(src[phnew:phnew+size])
        end=phnew+size
        bias=0x30000
        aliasload=(1,4,0,bias,bias,end,end,0x10000)
        ps.append(aliasload);put('Q',32,phnew);put('H',56,len(ps));ph=phnew
        put('Q',tags[5]+8,st[3]+bias);put('Q',sh+si*se+16,st[3]+bias)
        for sec in (s for s in ss if s[1]==2):
            for a in range(sec[4],sec[4]+sec[5],sec[9]):
                _,info,_,owner,va,_=rd('IBBHQQ',a)
                if info%16==3 and owner==si:put('Q',a+8,va+bias)
    ps[i]=(*l[:5],end,end,l[7])
    for i,p in enumerate(ps):put('II6Q',ph+i*pe,*p)
    return bytes(b)
def split_sections(src):
    """Give each section physically inside the grown string table its own file storage, leaving its virtual address."""
    b=bytearray(src); sh=struct.unpack_from('<Q',src,40)[0]; se,sn,names=struct.unpack_from('<HHH',src,58)
    ss=[struct.unpack_from('<II4QII2Q',src,sh+i*se) for i in range(sn)]
    sym=next(s for s in ss if s[1]==11); pool=ss[sym[6]]
    ph=struct.unpack_from('<Q',src,32)[0]; pe,pn=struct.unpack_from('<HH',src,54)
    p,l=next((ph+i*pe,struct.unpack_from('<II6Q',src,ph+i*pe)) for i in range(pn) if struct.unpack_from('<II',src,ph+i*pe)==(1,5))
    at=l[5]
    for i,s in enumerate(ss):
        if s==pool or s[1]==8 or not s[5] or not(pool[4]<=s[4] and s[4]+s[5]<=pool[4]+pool[5]):continue
        a=max(1,s[8]);at=(at+a-1)//a*a
        assert not any(src[at:at+s[5]])
        b[at:at+s[5]]=src[s[4]:s[4]+s[5]];struct.pack_into('<Q',b,sh+se*i+24,at);at+=s[5]
    assert at < 0xf000
    struct.pack_into('<QQ',b,p+32,at,at)
    return bytes(b)
