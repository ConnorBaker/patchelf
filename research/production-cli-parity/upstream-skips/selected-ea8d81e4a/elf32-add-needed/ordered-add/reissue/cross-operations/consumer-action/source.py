import struct
from pathlib import Path
data=bytearray(Path("before").read_bytes())
w=lambda i:struct.unpack_from('<I',data,i)[0]
ph=[struct.unpack_from('<8I',data,i) for i in range(w(28),w(28)+int.from_bytes(data[44:46],'little')*32,32)]
rw=next(x for x in ph if x[0]==1 and x[6]==6)
i=rw[1]
while w(i):
 if w(i)==10:
  print('fixed STRSZ',i+4,w(i+4),'-> 1')
  struct.pack_into('<I',data,i+4,1)
  break
 i+=8
else: raise RuntimeError('no STRSZ')
Path('short').write_bytes(data)
