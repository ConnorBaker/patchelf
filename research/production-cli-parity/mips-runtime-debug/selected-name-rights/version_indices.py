from pathlib import Path
import struct,json,gzip,sys
z=Path(sys.argv[1])
def elect(b):
 u=lambda i:struct.unpack_from('<I',b,i)[0]
 h=lambda i:struct.unpack_from('<H',b,i)[0]
 ph=[struct.unpack_from('<8I',b,u(28)+i*h(42)) for i in range(h(44))]
 sh=[struct.unpack_from('<10I',b,u(32)+i*h(46)) for i in range(h(48))]
 def pos(a):
    return next(p[1]+a-p[2] for p in ph if p[0]==1 and p[2]<=a<p[2]+p[4])
 dyn=next(p[1] for p in ph if p[0]==2); rows={}
 while u(dyn):
    rows[u(dyn)]=u(dyn+4);dyn+=8
 sec=next(s for s in sh if s[1]==0x6ffffffe)
 def chain(pool,p,n):
    ans=[]
    for _ in range(n):
        def ref(ix):return [ix,b[pool+ix:].split(b'\0',1)[0].decode()]
        aux=p+u(p+8);names=[]
        for _ in range(h(p+2)):
            names.append(ref(u(aux+8)));aux+=u(aux+12)
        ans.append([ref(u(p+4)),names]);p+=u(p+12)
    return ans
 return {'section':chain(sh[sec[6]][4],sec[4],sec[7]),'program':chain(pos(rows[5]),pos(rows[0x6ffffffe]),rows[0x6fffffff])}
res={}
for n in ['provider-both','provider-linked','provider-loaded','aux-both']:
 s=elect(gzip.decompress((z/'packet/fixtures'/(n+'.elf.gz')).read_bytes()));t=elect((z/(n+'.new')).read_bytes())
 assert s==t
 res[n]=dict(original=s,output=t)
print(json.dumps(res,indent=2))
