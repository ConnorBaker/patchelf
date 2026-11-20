"""Bounded ELF64LE AArch64 diagnostic realization; not a production writer."""
import struct

def tables(data):
    assert data[:6] == b'\x7fELF\x02\x01'
    assert struct.unpack_from('<HH',data,16)==(3,183)
    po,so=struct.unpack_from('<QQ',data,32)
    pw,pn,sw,sn=struct.unpack_from('<HHHH',data,54)
    assert (pw,sw)==(56,64)
    ps=[struct.unpack_from('<II6Q',data,po+i*pw) for i in range(pn)]
    ss=[struct.unpack_from('<II4QII2Q',data,so+i*sw) for i in range(sn)]
    return po,so,ps,ss

def origin(ps,address,size,page):
    found=[]
    for at in range(address,address+size):
        hits=[p[2]//page*page+at-p[3]//page*page for p in ps if p[0]==1 and p[5] and
              p[3]//page*page<=at<(p[3]+p[5]+page-1)//page*page]
        assert hits
        found.append(hits[-1])
    assert found==list(range(found[0],found[0]+size))
    return found[0]

def rows(data,at,size):
    result=[]
    for i in range(size//16):
        tag,value=struct.unpack_from('<QQ',data,at+16*i)
        if not tag:return result
        result.append((tag,value))
    raise AssertionError('missing original DT_NULL')

def construct(source,raw,force):
    po,so,ps,ss=tables(source)
    dyns=[(i,s) for i,s in enumerate(ss) if s[1]==6]
    assert len(dyns)==1
    _,dyn=dyns[0];pi=dyn[6];pool=ss[pi]
    assert pool[1]==3 and (pool[3],pool[4],pool[5])==(416,416,81)
    assert ps[0][:7]==(1,5,0,0,0,504,504)
    runtime=[p for p in ps if p[0]==2];assert len(runtime)==1
    worlds=[page for page in [4096,8192,16384,32768,65536]
            if all(p[3]%page==p[2]%page for p in ps if p[0]==1)]
    assert worlds==[4096,8192]
    locations={(dyn[4],dyn[5])}
    for page in worlds:
        p=runtime[0];locations.add((origin(ps,p[3],p[5],page),p[5]))
    base=ps[0][2]+ps[0][5];address=ps[0][3]+ps[0][5]
    payload=source[pool[4]:pool[4]+pool[5]]+raw+b'\0'
    end=base+len(payload)
    assert base==504 and end<=len(source) and not any(source[base:end])
    assert all(s[1]==8 or not s[5] or end<=s[4] or s[4]+s[5]<=base for s in ss)
    assert all(p[0] in (0,1) or not p[5] or end<=p[2] or p[2]+p[5]<=base for p in ps)
    assert all(p[0]!=1 or i==0 or address+len(payload)<=p[3] for i,p in enumerate(ps))
    b=bytearray(source);b[base:end]=payload
    struct.pack_into('<QQ',b,po+32,end,end)
    struct.pack_into('<QQQ',b,so+pi*64+16,address,base,len(payload))
    writes=[]
    for at,size in sorted(locations):
        old=rows(source,at,size)
        assert sum(t==5 for t,_ in old)==sum(t==10 for t,_ in old)==1
        assert sum(t in (15,29) for t,_ in old)<=1
        new=[(t,address if t==5 else len(payload) if t==10 else v) for t,v in old]
        path=next((i for i,(t,_) in enumerate(new) if t in (15,29)),None)
        if path is None:new.append((15 if force else 29,pool[5]))
        else:new[path]=(15 if force else 29,pool[5])
        assert (len(new)+1)*16<=size
        for i,(t,v) in enumerate(new+[(0,0)]):struct.pack_into('<QQ',b,at+16*i,t,v)
        writes.append(dict(offset=at,size=size,old=old,new=new))
    owners=[]
    for tableIndex,table in enumerate(ss):
        if table[1] not in (2,11):continue
        assert table[9]==24 and table[5]%24==0
        for ordinal in range(table[5]//24):
            at=table[4]+24*ordinal
            name,info,other,owner,value,size=struct.unpack_from('<IBBHQQ',source,at)
            if owner!=pi:continue
            assert pool[3]<=value<=pool[3]+pool[5] and size<=pool[3]+pool[5]-value
            offset=value-pool[3];newValue=address+offset
            struct.pack_into('<Q',b,at+8,newValue)
            owners.append(dict(table=tableIndex,ordinal=ordinal,type=info%16,owner=owner,
                               valueCell=at+8,oldValue=value,newValue=newValue,poolOffset=offset,size=size))
    assert b[pool[4]:pool[4]+pool[5]]==source[pool[4]:pool[4]+pool[5]]
    return bytes(b),dict(symbolOwners=owners,poolBase=base,poolAddress=address,poolSize=len(payload),index=pool[5],worlds=worlds,dynamicTables=writes,
                         changedBytes=sum(x!=y for x,y in zip(source,b)),sameSize=len(source)==len(b))

def linked_counted(data,n):
    _,_,_,ss=tables(data);dyn=next(s for s in ss if s[1]==6);pool=ss[dyn[6]]
    return [(t,data[pool[4]+i:pool[4]+min(i+n,pool[5])].hex()) for t,i in rows(data,dyn[4],dyn[5]) if t in (15,29)]
