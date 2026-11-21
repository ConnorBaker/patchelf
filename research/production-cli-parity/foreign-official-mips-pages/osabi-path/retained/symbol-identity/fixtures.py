"""Exchange two equal-valued, separately owned STT_OBJECT declarations in a MIPS package."""
import gzip,sys,struct,hashlib,json
from pathlib import Path
orig,d=map(Path,sys.argv[1:]);b=bytearray(gzip.decompress(orig.read_bytes()))
u=lambda off:struct.unpack_from('<I',b,off)[0]
h=u(32);count=struct.unpack_from('<H',b,48)[0];secs=[struct.unpack_from('<10I',b,h+40*i) for i in range(count)];shstr=secs[struct.unpack_from('<H',b,50)[0]][4]
def z(p):return bytes(b[p:b.index(0,p)]).decode()
names=[z(shstr+r[0]) for r in secs]
ti=names.index('.symtab');tab=secs[ti];strings=secs[tab[6]][4];slot=lambda i:tab[4]+16*i
def patch(a,i,s,f):
 r=secs[s];j=slot(i);struct.pack_into('<II',a,j+4,r[3]+f,1);a[j+12]=(a[j+12]&240)|1;struct.pack_into('<H',a,j+14,s)
def info(a,i):
 j=slot(i);n,v,l,info,other,k=struct.unpack_from('<IIIBBH',a,j);return [i,z(strings+n),names[k],v,int(a[secs[k][4]+v-secs[k][3]])]
p,q=names.index('.rodata'),names.index('.data')
def at(s,v):
 r=secs[s];return b[r[4]:r[4]+r[5]].index(v)
i,j=50,53;patch(b,i,p,at(p,0));patch(b,j,q,at(q,0));a=bytearray(b);patch(a,i,q,at(q,0));patch(a,j,p,at(p,0));neg=bytearray(a)
s=secs[p];w=next(i for i in range(s[5]) if b[s[4]+i]!=0);patch(neg,j,p,w)
ren=bytearray(b);ren[slot(i):slot(i)+4],ren[slot(j):slot(j)+4]=b[slot(j):slot(j)+4],b[slot(i):slot(i)+4]
for n,data in [('before',b),('swapped',a),('different',neg),('rename',ren)]:
 (d/n).write_bytes(data);print(n,hashlib.sha256(data).hexdigest(),info(data,i),info(data,j))
