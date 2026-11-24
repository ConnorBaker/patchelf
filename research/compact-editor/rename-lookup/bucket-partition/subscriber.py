from pathlib import Path
import sys,struct,subprocess as sp
r,old,new,canon,d=map(lambda p:Path(p).resolve(),sys.argv[1:])
sys.path.insert(0,str(r/'editor/tests'))
from comparison import library,sections,run
from rename import fixture,symbol_names
def make(q,at):
 q.mkdir();script=q/'hash.ld';script.write_text(f'SECTIONS {{ .gnu.hash : {{ padding_export_watch = . + {at}; *(.gnu.hash) }} }} INSERT BEFORE .dynsym;\n')
 def build(out,src,*flags):
  library(out,src+'\nunsigned char padding_export_watch=5; int padding_export_peek(void){return padding_export_watch;}\n',*flags,'-Wl,-T,'+str(script))
 out=q/'in.so';fixture(out,'gnu',build);return out
def bloom(raw,names):
 h=next(z for z in sections(raw)[2] if z[1]==0x6ffffff6)
 _,first,n,shift=struct.unpack_from('<4I',raw,h[4]); bits=[0]*n
 for name in names[first:]:
  v=5381
  for c in name.encode():v=(33*v+c)&0xffffffff
  bits[(v//64)%n]|=1<<(v%64)|1<<((v>>shift)%64)
 return h[4],b''.join(w.to_bytes(8,'little') for w in bits)
def peek(f):
 return int(sp.check_output([sys.executable,'-c','import sys,ctypes; print(ctypes.CDLL(sys.argv[1]).padding_export_peek())',f]))
def calls(file):
 i=symbol_names(file,sections).index('new_versioned_provider')
 assert sp.check_output([d.parent/'lookup',file,'new_versioned_provider',str(i),'vapi']).split()[:4]==[b'22',b'11',b'22',b'22']
d.mkdir();sample=make(d/'measure',16);names=symbol_names(sample,sections);raw=sample.read_bytes()
at,a=bloom(raw,names); _,b=bloom(raw,['new_versioned_provider' if x=='vapi' else x for x in names]); assert raw[at+16:at+16+len(a)]==a
kept=next(i for i,(x,y) in enumerate(zip(a,b)) if x!=y and (x|y)==x)
same=min((i for i,(x,y) in enumerate(zip(a,b)) if i!=kept and x==y),key=lambda i:abs(i-kept))
for role,i in [('stale',kept),('equal',same)]:
 src=make(d/role,16+i);raw=src.read_bytes();names=symbol_names(src,sections);at,a=bloom(raw,names)
 rows=sections(raw)[2];sym=next(z for z in rows if z[1]==11);idx=names.index('padding_export_watch')
 _,info,_,owner,va,size=struct.unpack_from('<IBBHQQ',raw,sym[4]+idx*sym[9]);h=rows[owner]
 assert (info&15)==1 and size==1 and h[1]==0x6ffffff6 and va==h[3]+16+i and peek(src)==a[i]
 mp=src.parent/'map';mp.write_text('vapi new_versioned_provider\n')
 for tag,tool in [('selected',old),('groups',new),('canonical',canon)]:
  dst=src.parent/tag;dst.write_bytes(b'sentinel')
  p=run([tool,'--rename-dynamic-symbols',mp,'--output',dst,src],ok=False)
  if role=='stale' and tag=='canonical':
   assert p.returncode and 'observed storage' in p.stderr and dst.read_bytes()==b'sentinel',(p.stderr,role,i)
   print(role,i,tag,p.stderr.strip())
  else:
   assert not p.returncode,(p.stderr,role,i,tag)
   calls(dst); assert peek(dst)==peek(src)
   print(role,i,tag,peek(dst))
 if role=='stale':
  f=src.parent/'groups';raw=bytearray(f.read_bytes());at,bits=bloom(raw,symbol_names(f,sections));raw[at+16:at+16+len(bits)]=bits
  straight=src.parent/'minimum-bloom.so';straight.write_bytes(raw);calls(straight);assert peek(straight)!=peek(f)
  print('independently encoded minimal bloom: four lookups unchanged, byte',peek(f),'becomes',peek(straight))
