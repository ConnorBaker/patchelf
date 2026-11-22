from pathlib import Path
import gzip,runpy,sys,struct
T,script,g,test=map(Path,sys.argv[1:]); src=gzip.decompress(g.read_bytes());r=runpy.run_path(str(script));E=r["roles"](test)
for name in ['none','moved','fixed','generic','missaddr','wrongbytes']:
 b,c=r['image'](src,test,'none' if name=='none' else 'moved' if name in ('moved','generic') else 'fixed')
 if name in ('generic','missaddr','wrongbytes'):
  def mutate(z):
   z=bytearray(z);e=E(z);i=e.which(0x6fffffb0);struct.pack_into('<I',z,e.po+56*i,42)
   if name=='missaddr':struct.pack_into('<Q',z,e.po+56*i+16,0xdeadbeef)
   return z
  b,c=map(mutate,(b,c))
 if name=='wrongbytes': c=bytearray(c);e=E(c);i=e.which(42);c[e.ph[i][2]]=ord('!')
 (T/(name+'.src')).write_bytes(b);(T/(name+'.candidate')).write_bytes(c)
