from pathlib import Path
import struct,subprocess
import sys
base=sys.argv[1];s=Path(base).read_bytes()
symbols={l.split()[-1]:int(l.split()[1],16) for l in subprocess.check_output(['readelf','-sW',base],text=True).splitlines() if l.split() and l.split()[-1] in ('pc_rva','disp','markA','markB','_start','original')}
def u(b,p):return struct.unpack_from('<I',b,p)[0]
def st(b,p,v):struct.pack_into('<I',b,p,v)
def view(b):
 ph=u(b,28);n=struct.unpack_from('<H',b,44)[0]
 ps=[(ph+32*i,struct.unpack_from('<8I',b,ph+32*i)) for i in range(n)]
 def mapped(va,size):
  loc,=[p[1]+va-p[2] for _,p in ps if p[0]==1 and p[2]<=va and va+size<=p[2]+p[4]]
  return loc
 _,d=next(x for x in ps if x[1][0]==2)
 tags={}
 for i in range(d[1],d[1]+d[4],8):
  k=u(b,i)
  if not k: break
  tags[k]=u(b,i+4)
 return ps,mapped,tags
for name,alias in [('alias',True),('disjoint',False)]:
 b=bytearray(s);ps,m,tags=view(b);rel=m(tags[17],8);assert tags[18]==tags[19]==8 and u(b,rel+4)==8 and tags[0x6ffffffa]==1
 path=tags[5]+tags[29]+3;assert b[m(path,4):m(path,4)+4]==b'aaa\0'
 # source declares the pool LOAD writable; identical permission change in both cases
 for off,p in ps:
  if p[0]==1 and p[2]<=path<path+4<=p[2]+p[4]:st(b,off+24,p[6]|2)
 site=path if alias else symbols['original'];st(b,rel,site)
 st(b,m(symbols['disp'],4),tags[17]);st(b,m(symbols['pc_rva'],4),symbols['_start']+5); assert site%4==0
 p=Path(base+'-'+name);p.write_bytes(b);p.chmod(0o755);print(name,hex(site),hex(u(b,m(site,4))),hex(u(b,rel+4)))
