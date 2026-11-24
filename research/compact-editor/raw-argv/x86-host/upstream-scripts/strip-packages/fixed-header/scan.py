from pathlib import Path
import os,struct,sys,collections
samples=collections.Counter(); aliases=[]; seen=set()
sources=[Path('/usr/bin'),Path('/usr/lib/aarch64-linux-gnu')]
nx=Path('/nix/store')
for n in ('*-hello-*','*-coreutils-*','*-zlib-*','*-gcc-wrapper-*'):
 for f in nx.glob(n):
  for child in ['lib','bin']:
   if (f/child).is_dir():sources.append(f/child)
for dir in sources:
 for p in dir.iterdir():
  try:
   if not p.is_file():continue
   s=p.stat(); identity=(s.st_dev,s.st_ino)
   if identity in seen:continue
   seen.add(identity)
   with p.open('rb') as f:
    h=f.read(64)
    if h[:6]!=b'\x7fELF\2\1' or struct.unpack_from('<H',h,16)[0] not in (2,3):continue
    at=struct.unpack_from('<Q',h,32)[0];stride,n=struct.unpack_from('<HH',h,54)
    if stride!=56:continue
    f.seek(at); rows=[struct.unpack('<II6Q',f.read(stride)) for _ in range(n)]
  except (OSError,struct.error):continue
  ls=[r for r in rows if r[0]==1]; samples['ELF']+=1
  if not any(l[5]>0 and l[5]==l[6] for l in ls):continue
  for i,l in enumerate(ls):
   _,flags,off,va,_,sz,ms,_=l
   if not sz or ms!=sz or not flags&4:continue
   oend=off+sz; vend=va+ms
   # The new source tail has to remain disjoint in file and VA.
   avail=min([s.st_size-oend]+[r[2]-oend for r in ls if r!=l and r[5] and r[2]>=oend]+[r[3]-vend for r in ls if r!=l and r[6] and r[3]>=vend])
   if avail<=0:continue
   for page in (4096,8192,16384,32768,65536):
    if not all(r[2]%page==r[3]%page for r in ls):continue
    first=(vend+page-1)//page; last=(vend+avail+page-1)//page
    for other in ls:
     _,flags2,o2,v2,_,n2,m2,_=other
     if other==l or not m2 or flags!=flags2:continue
     lo=max(first,v2//page);hi=min(last,(v2+m2+page-1)//page)
     if lo<hi and (va//page-off//page)==(v2//page-o2//page):
      aliases.append((str(p),off,oend,avail,page,other[2],(lo,hi)))
print('files',samples['ELF'],'candidate equal overlapping LOAD/page pairs',len(aliases))
print(*aliases[:15],sep='\n')
