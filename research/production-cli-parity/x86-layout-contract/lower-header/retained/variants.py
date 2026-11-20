"""Generate the three single-role variants from the pinned x86 main-no-pie."""
import argparse
from pathlib import Path
import struct

p=argparse.ArgumentParser()
p.add_argument('source', type=Path)
p.add_argument('out', type=Path)
a=p.parse_args()
a.out.mkdir()
source=a.source.read_bytes()
def write(name,b):
    target=a.out/name
    target.write_bytes(b)
    target.chmod(0o755)
poff=struct.unpack_from('<Q',source,32)[0]
pnum=struct.unpack_from('<H',source,56)[0]
for name,kind,addr in [('dormant-note',4,0x3ff040),('padding-ref',0x6474e550,0x3ffff8)]:
    b=bytearray(source)
    heads=[poff+56*i for i in range(pnum) if struct.unpack_from('<I',b,poff+56*i)[0]==0x6474e550]
    pos,=heads
    old=struct.unpack_from('<II6Q',b,pos)
    struct.pack_into('<II6Q',b,pos,kind,4,old[2],addr,addr,24,24,4)
    write(name,b)
b=bytearray(source)
soff=struct.unpack_from('<Q',b,40)[0]
width,count,ni=struct.unpack_from('<HHH',b,58)
names=struct.unpack_from('<Q',b,soff+ni*width+24)[0]
for i in range(count):
    idx=struct.unpack_from('<I',b,soff+width*i)[0]
    if b[names+idx:].split(b'\0',1)[0]==b'.text':
        struct.pack_into('<I',b,soff+width*i,0)
        write('unnamed-src',b)
        break
else:
    raise ValueError('No .text in fixture')
