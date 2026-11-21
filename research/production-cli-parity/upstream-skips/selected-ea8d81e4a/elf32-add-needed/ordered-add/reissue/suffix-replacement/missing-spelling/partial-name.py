from pathlib import Path
import struct
base=Path('data/witnessed.split').read_bytes()
off=struct.unpack_from('<I',base,32)[0]
width,n=struct.unpack_from('<HH',base,46)
sections=[struct.unpack_from('<10I',base,off+i*width) for i in range(n)]
[dyn]=[r for r in sections if r[1]==6]
pool=sections[dyn[6]]
positions=[]
for p in range(dyn[4],dyn[4]+dyn[5],8):
 tag,i=struct.unpack_from('<II',base,p)
 if tag==0:break
 if tag!=1:continue
 start=pool[4]+i
 if base[start:base.index(0,start)]==b'libbar.so':positions.append(start)
[where]=positions
b=bytearray(base);b[where:where+4]=b'foo\0'
Path('data/foo-linked-only').write_bytes(b)
