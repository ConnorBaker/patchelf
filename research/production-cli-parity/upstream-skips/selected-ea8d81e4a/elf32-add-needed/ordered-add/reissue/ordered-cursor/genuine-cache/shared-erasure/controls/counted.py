from pathlib import Path
import struct
a=Path('cached').read_bytes()
sh=struct.unpack_from('<I',a,32)[0]
dy=next(i for i in range(struct.unpack_from('<H',a,48)[0]) if struct.unpack_from('<I',a,sh+i*40+4)[0]==6)
tab=struct.unpack_from('<I',a,sh+dy*40+24)[0]
pos,size=struct.unpack_from('<II',a,sh+tab*40+16)
pool=a[pos:pos+size]
Path('found.req').write_bytes(b'libbar.so\x00$ORIGIN')
Path('missing.req').write_bytes(b'libbar.so\x00!ORIGIN')
Path('probe.req').write_bytes(b'printf\x00putchar')
for split in ['same','different']:
 b=bytearray(a+pool)
 struct.pack_into('<I',b,sh+tab*40+16,len(a))
 if split=='different':
    b[pos+pool.index(b'putchar')]=ord('P')
 Path('pool-'+split).write_bytes(b)
