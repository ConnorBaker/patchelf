from pathlib import Path as P
import struct
p=P('data/add-needed-anchor-stripped.first');b=p.read_bytes()
o=struct.unpack_from('<I',b,28)[0];n=struct.unpack_from('<H',b,44)[0]
rows=[struct.unpack_from('<8I',b,o+i*32) for i in range(n)]
li=next(i for i,r in enumerate(rows) if r[0]==0x6474e552);r=rows[li];ri=next(i for i,s in enumerate(rows) if s[:1]==(1,) and s[1:3]==r[1:3])
k=r[1]
assert struct.unpack_from('<I',b,k)==(1,) and struct.unpack_from('<I',b,k+24)==(18,)
for label,pos,value in [('foreign-tag',k+24,0x70001234),('no-read',o+ri*32+24,2),('relro-less',o+li*32+16,r[4]-8),('relro-more',o+li*32+16,r[4]+8)]:
 c=bytearray(b);struct.pack_into('<I',c,pos,value);(P('data')/label).write_bytes(c)
