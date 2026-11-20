"""Compare actual ELF32 LE programs that inspect the second mapped program-header type."""
import struct,sys
from pathlib import Path
base=Path(sys.argv[1]).read_bytes()
out=Path(sys.argv[2]);out.mkdir()
for active in [False,True]:
 b=bytearray(base)
 ps,ss=struct.unpack_from('<II',b,28); phn,shstride,shn,shstr=struct.unpack_from('<HHHH',b,44)
 assert (ps,phn,shstride)==(52,3,40)
 rows=[list(struct.unpack_from('<10I',b,ss+i*40)) for i in range(shn)]
 row=rows[shstr];strings=b[row[4]:row[4]+row[5]]
 if active:
  b+=bytes(0x500-len(b))
  struct.pack_into('<II',b,52+2*32+16,0x440,0x440)
  struct.pack_into('<8I',b,52+32,2,0x400,0x400400,0x400400,24,24,4,4)
  struct.pack_into('<6I',b,0x400,5,0x400420,10,1,0,0)
  ni=len(strings);strings+=b'.dynamic\0.dynstr\0'
  rows.extend([[ni,6,2,0x400400,0x400,24,shn+1,0,4,8],[ni+9,3,2,0x400420,0x420,1,0,0,1,0]])
  row[4]=len(b);row[5]=len(strings);b+=strings;b+=bytes(-len(b)%4)
  struct.pack_into('<I',b,32,len(b));struct.pack_into('<H',b,48,len(rows))
  for row in rows:b+=struct.pack('<10I',*row)
 p=out/('present' if active else 'absent');p.write_bytes(b);p.chmod(0o755)
