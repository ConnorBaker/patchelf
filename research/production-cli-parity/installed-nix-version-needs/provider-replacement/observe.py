"""Independent bounds-checked ELF64LE observations for the GNU-linked fixture."""
import struct

def roles(data):
    at=lambda fmt,o:struct.unpack_from("<"+fmt,data,o)
    ph,sh=at("QQ",32);pw,pn,sw,sn=at("HHHH",54)
    ps=[at("II6Q",ph+i*pw) for i in range(pn)]
    ss=[at("II4QII2Q",sh+i*sw) for i in range(sn)]
    def unique(xs):
        x,=xs
        return x
    def file(va,n):
        h=unique(h for h in ps if h[0]==1 and h[3]<=va and va+n<=h[3]+h[5])
        return h[2]+va-h[3]
    dyn=unique(h for h in ps if h[0]==2)
    def entries(pos,size):
        rows=[]
        for i in range(pos,pos+size-15,16):
            tag,val=at("QQ",i)
            if not tag:return rows
            rows.append((tag,val))
        raise ValueError("unterminated dynamic")
    actual=entries(dyn[2],dyn[5]);ds=unique(s for s in ss if s[1]==6)
    named=entries(ds[4],ds[5]);role=unique(s for s in ss if s[1]==0x6ffffffe);pool=ss[role[6]]
    def one_tag(t):
        return unique(v for k,v in actual if k==t)
    n,lo,sz=one_tag(0x6fffffff),one_tag(5),one_tag(10)
    rt=file(one_tag(0x6ffffffe),16)
    mapped=unique(h for h in ps if h[0]==1 and h[2]<=rt< h[2]+h[5]);limit=mapped[2]+mapped[5]-rt
    return {'linked':(role[4],role[5],role[7],pool[4],pool[5],named),'runtime':(rt,limit,n,file(lo,sz),sz,actual)}

def read(data,region):
    base,size,count,pool,psize,dyn=region
    def get(fmt,pos):
        if pos<base or pos+16>base+size: raise ValueError("version record outside bound")
        return struct.unpack_from("<"+fmt,data,pos)
    def name(index):
        if index>=psize: raise ValueError("name exceeds string pool")
        return data[pool+index:data.index(0,pool+index,pool+psize)].decode('ascii')
    nodes=[];pos=base;physical=[]
    for i in range(count):
        ver,n,idx,aux,nxt=get('HHIII',pos)
        if ver!=1:raise ValueError(f"vn_version={ver}")
        children=[];c=pos+aux;positions=[]
        for k in range(n):
            h,f,o,s,j=get('IHHII',c);children.append([h,f,o,name(s)]);positions.append(c-base)
            if bool(j)!=(k+1<n):raise ValueError("auxiliary count and next disagree")
            c+=j
        nodes.append([ver,name(idx),children]);physical.append([pos-base,positions])
        if bool(nxt)!=(i+1<count):raise ValueError("parent count and next disagree")
        pos+=nxt
    return dict(needed=[name(v) for t,v in dyn if t==1],demands=nodes,positions=physical)
def reorder(data):
    region=roles(data)['linked'];orig=read(data,region)
    start,size,count,*_=region
    buf=bytearray(data)
    child=count*16
    for i,(p,cs) in enumerate(orig['positions']):
        offset=16*i
        words=list(struct.unpack_from('<HHIII',data,start+p))
        words[3]=child-offset;words[4]=16 if i+1<count else 0
        struct.pack_into('<HHIII',buf,start+offset,*words)
        for j,c in enumerate(cs):
            b=list(struct.unpack_from('<IHHII',data,start+c));b[-1]=16 if j+1<len(cs) else 0
            struct.pack_into('<IHHII',buf,start+child,*b);child+=16
    assert child==size
    for name,role in roles(buf).items():assert read(buf,role)['demands']==orig['demands']
    return bytes(buf)
