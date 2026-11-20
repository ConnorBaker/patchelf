from pathlib import Path
import struct,sys,json
d=Path(sys.argv[1]); rows=[]
for n in ('cli','lib'):
    orig=(Path(sys.argv[2])/(n+'-cached')).read_bytes()
    data=bytearray((d/(n+'True.out')).read_bytes());so=struct.unpack_from('<Q',orig,40)[0];sn=struct.unpack_from('<H',orig,60)[0]
    sht=[struct.unpack_from('<IIQQQQIIQQ',orig,so+i*64) for i in range(sn)]
    ans=[]
    for ti,t in enumerate(sht):
        if t[1]!=11: continue
        st=sht[t[6]]
        for i in range(t[5]//24):
            name,info,other,shndx,addr,size=struct.unpack_from('<IBBHQQ',orig,t[4]+24*i)
            if info&15!=1 or not(0<shndx<len(sht)) or not size: continue
            owner=sht[shndx]
            if owner[1]==8 or not(owner[2]&2) or not(owner[3]<=addr and addr+size<=owner[3]+owner[5]):continue
            p=owner[4]+addr-owner[3]; nm=orig[st[4]+name:].split(b'\0',1)[0].decode('ascii','replace')
            if not (0<size<=256 and (not owner[2]&1) and orig[p]==data[p]):continue
            ans.append((size,ti,i,p,nm))
    size,ti,i,p,name=min(ans)
    data[p]^=1;(d/(n+'-object-negative.out')).write_bytes(data);rows.append(dict(file=n,size=size,table=ti,symbol=i,pos=p,name=name))
print(json.dumps(rows,indent=2))
