from pathlib import Path
import struct,sys
b=bytearray(Path(sys.argv[1]).read_bytes()); dest=Path(sys.argv[2])
p=64+56; d=0xff10
b[d:d+32]=b[d+16:d+32]+b[d:d+16]
b[416+38:416+46]=b'/aa\0/aa\0'
for ext in [False,True]:
 c=b.copy()
 c.extend(bytes(131072-len(c)))
 c[0x1fed0:0x20000]=b[0xfed0:0x10000]
 struct.pack_into('<Q',c,p+8,0x1fed0)
 if ext:struct.pack_into('<Q',c,d+65536+8,42)
 (dest/('counter.so' if ext else 'control.so')).write_bytes(c)
