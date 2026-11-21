"""Independent bounded interpretation for the two archived ELF32 package clients."""
import struct, json, hashlib
from pathlib import Path
def check(src):
 b=src.read_bytes(); u=lambda p:struct.unpack_from('<I',b,p)[0]; H=lambda p:struct.unpack_from('<H',b,p)[0]
 ph=[struct.unpack_from('<8I',b,u(28)+i*H(42)) for i in range(H(44))]
 sh=[struct.unpack_from('<10I',b,u(32)+i*H(46)) for i in range(H(48))]
 def backing(addr):
  owners=[p for p in ph if p[0]==1 and p[4] and p[2]//4096<=addr//4096<(p[2]+p[4]+4095)//4096]
  p=owners[-1];return p[1]//4096*4096+addr-p[2]//4096*4096
 # Linker-resolved immediate in the original C enumerator; stripped input still contains it.
 assert b[backing(0x08001491)]==0xb8 or 0xb8<=b[backing(0x08001491)]<=0xbf
 anchor=u(backing(0x08001492)); dyn,=[p for p in ph if p[0]==2]; sec,=[s for s in sh if s[1]==6]
 # Re-elect both PHTs independently: execve's file array and AT_PHDR-resident array.
 hdr,=[p for p in ph if p[0]==6]; mapped=[struct.unpack('<8I',bytes(b[backing(hdr[2]+i*H(42)+j)] for j in range(32))) for i in range(H(44))]
 dyn2,=[p for p in mapped if p[0]==2]
 writes={};views={}
 for role,start,at,linked in [('compiled',anchor,backing,None),('linked',sec[4],lambda x:x,sh[sec[6]]),('main',dyn[2],backing,None),('opened',dyn2[2],backing,None)]:
  rows=[];p=start
  while (tag:=u(at(p)))!=0: rows.append((tag,u(at(p+4)),at(p+4)));p+=8
  base=linked[4] if linked else [x for t,x,_ in rows if t==5][-1]
  spell=lambda i: at(base+i)
  refs=[]
  for t,i,cell in rows:
   if t!=1:continue
   k=0
   while b[spell(i+k)]:k+=1
   name=bytes(b[spell(i+v)] for v in range(k))
   if name==b'libfoo.so':
    cut=i+3;assert bytes(b[spell(cut+v)] for v in range(7))==b'foo.so\0'
    assert writes.setdefault(cell,cut)==cut; refs.append([cell,i,cut,spell(i),spell(cut+6)])
  assert len(refs)==1;views[role]=refs
 out=bytearray(b)
 for cell,i in writes.items():struct.pack_into('<I',out,cell,i)
 assert out==Path(str(src)+'.suffix').read_bytes()
 return {'views':views,'output':hashlib.sha256(out).hexdigest()}
print(json.dumps({p.name:check(p) for p in sorted(Path('data').glob('*.2'))},indent=2))
