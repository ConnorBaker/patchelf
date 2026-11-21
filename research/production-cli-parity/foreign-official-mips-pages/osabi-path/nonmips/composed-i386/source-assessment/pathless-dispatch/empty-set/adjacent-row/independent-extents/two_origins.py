from pathlib import Path
import struct
for k in ('separate-owner','unequal-active'):
 b=bytearray(Path('src.elf').read_bytes()); w=lambda x:struct.unpack_from('<I',b,x)[0]
 ph=w(28);sh=w(32);ps,pn,ss,sn=struct.unpack_from('<4H',b,42)
 p,=[p for p in range(ph,ph+ps*pn,ps) if w(p)==2]
 s,=[p for p in range(sh,sh+ss*sn,ss) if w(p+4)==6];o=w(s+16)
 for c,n in ((p+16,208),(p+20,240),(s+20,200)):struct.pack_into('<I',b,c,n)
 payload=bytearray(b[o:o+240])
 if k=='unequal-active':struct.pack_into('<I',payload,8,0x12341234)
 off=(len(b)+3)&~3;b.extend(bytes(off-len(b))+payload);struct.pack_into('<I',b,s+16,off)
 Path(k+'.elf').write_bytes(b)
