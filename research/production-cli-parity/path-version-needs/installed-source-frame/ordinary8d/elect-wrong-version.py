"""Remove only the elected __cxa_throw version halfword from the ordinary Nix output."""
from pathlib import Path
import struct,sys
before,out=map(Path,sys.argv[1:])
b=bytearray(before.read_bytes())
ph,=struct.unpack_from('<Q',b,32)
stride,count=struct.unpack_from('<HH',b,54)
headers=[struct.unpack_from('<II6Q',b,ph+i*stride) for i in range(count)]
dynamic,=[p for p in headers if p[0]==2]
def origin(va,n):
    p,=[p for p in headers if p[0]==1 and p[3]<=va and va+n<=p[3]+p[5]]
    return p[2]+va-p[3]
rows={}
for pos in range(dynamic[2],dynamic[2]+dynamic[5],16):
    tag,val=struct.unpack_from('<QQ',b,pos)
    if not tag: break
    rows[tag]=val
hits=[]
for i in range(0,rows[2],24):
    info,=struct.unpack_from('<Q',b,origin(rows[23]+i+8,8))
    if info&0xffffffff!=1026: continue
    sym=info>>32
    si,=struct.unpack_from('<I',b,origin(rows[6]+rows[11]*sym,4))
    start=origin(rows[5]+si,1)
    if b[start:b.index(0,start)]==b'__cxa_throw': hits.append(sym)
sym,=set(hits)
off=origin(rows[0x6ffffff0]+2*sym,2)
old,=struct.unpack_from('<H',b,off)
assert old==4
struct.pack_into('<H',b,off,1)
with out.open('xb') as f:f.write(b)
print(f'ordinal {sym}, file offset {off}, version {old} to 1')
