from pathlib import Path
import struct,runpy,sys,gzip
d=Path.cwd(); base=Path(sys.argv[1]).resolve()/'research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/on-d9e9'
runpy.run_path(str(base/'cases.py'))['sources'](d)
b=(d/'i386').read_bytes()
u=runpy.run_path(str(base/'retained-names/pool-users/generate.py'))
for k in ['indexed','weak','unused']:(d/k).write_bytes(u['case'](b,k))
s=bytearray(b)
p=struct.unpack_from('<I',s,28)[0]; width,count=struct.unpack_from('<HH',s,42)
i=next(p+i*width for i in range(count) if struct.unpack_from('<I',s,p+i*width)[0]==2)
struct.pack_into('<I',s,i+16,0);(d/'empty').write_bytes(s)
struct.pack_into('<I',s,i,0);(d/'absent').write_bytes(s)
(d/'plain').write_bytes(gzip.decompress((base/'retained-names/imports/combined/native/unversioned/libconsumer.so.gz').read_bytes()))
import struct
from pathlib import Path
b=bytearray(Path('unused').read_bytes())
q=lambda f,o:struct.unpack_from('<'+f,b,o)
ph=q('I',28)[0];z,n=q('HH',42);phs=[q('8I',ph+i*z) for i in range(n)]
base=next(p[2] for p in phs if p[0]==1 and p[1]==0)
def off(va):
 p=next(p for p in phs if p[0]==1 and p[2]<=va<p[2]+p[4]);return p[1]+va-p[2]
p=next(p for p in phs if p[0]==2); dyn={q('I',i)[0]:i for i in range(p[1],p[1]+p[4],8)}
table=off(q('I',dyn[17]+4)[0])
struct.pack_into('<II',b,table,base+4,8)
Path('relative').write_bytes(b)
bad=bytearray(b);struct.pack_into('<I',bad,table,0xffffffff);Path('overflow').write_bytes(bad)
struct.pack_into('<I',b,dyn[11]+4,15);Path('conflict').write_bytes(b)
b=bytearray(Path('overflow').read_bytes()); b[7]=3; Path('overflow-id').write_bytes(b)
