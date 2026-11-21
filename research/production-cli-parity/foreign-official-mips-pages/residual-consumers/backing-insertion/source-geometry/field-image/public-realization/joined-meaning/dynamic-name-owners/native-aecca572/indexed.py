"""Independent readback scoped to the ELF32, little-endian, file-backed resources of this fixture family."""
import struct
def image(b):
 u16=lambda p:struct.unpack_from('<H',b,p)[0];u32=lambda p:struct.unpack_from('<I',b,p)[0]
 assert b[:6]==b'\x7fELF\x01\x01'
 nph=u16(44);plen=u16(42);phoff=u32(28);shoff=u32(32)
 def program(off):return [struct.unpack_from('<8I',b,off+i*plen) for i in range(nph)]
 sh=[struct.unpack_from('<10I',b,shoff+i*u16(46)) for i in range(u16(48))]
 ps=program(phoff);loads=[s for s in ps if s[0]==1]; dyn,=[s for s in sh if s[1]==6];pool=sh[dyn[6]]
 tags={1,14,15,29,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff}
 def rows(base,size):
  for i in range(base,base+size,8):
   k,n=struct.unpack_from('<II',b,i)
   if not k:return
   yield [i,k,n]
  raise ValueError('unterminated DYNAMIC')
 def read(rs,p,n):
  assert 0<=p<=p+n<=len(b)
  return dict(poolFile=p,size=n,rows=[[i,k,v,b[p+v:b.index(0,p+v,p+n)].hex()] for i,k,v in rs if k in tags])
 linked=read(list(rows(dyn[4],dyn[5])),pool[4],pool[5]);mapped={}
 for pg in [4096,8192,16384,32768,65536]:
  assert all((s[1]-s[2])%pg==0 for s in loads)
  def physical(va):
   # Reverse header order handles overlapping rounded pages. Every elected
   # reference here also has original nominal file backing in its owning LOAD.
   for s in reversed(loads):
    if s[2]//pg*pg<=va<(s[2]+s[5]+pg-1)//pg*pg:
     assert s[2]<=va<s[2]+s[4],(s,va,pg)
     return s[1]+va-s[2]
   raise ValueError('unmapped')
  first=next(s for s in loads if s[1]<=phoff<s[1]+s[4])
  linux=first[2]+phoff-first[1];phdr,=[s[2] for s in ps if s[0]==6]
  for use,origin in [('main',physical(linux)),('opened',physical(phdr))]:
   pd,=[s for s in program(origin) if s[0]==2]
   rs=list(rows(physical(pd[2]),pd[4]));start,=[v for _,k,v in rs if k==5];length,=[v for _,k,v in rs if k==10];file=physical(start)
   assert physical(start+length-1)==file+length-1
   mapped[f'{pg}-{use}']=read(rs,file,length)
 return dict(linked=linked,**mapped)
