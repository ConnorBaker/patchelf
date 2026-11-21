"""Constrain the declared i386 DYNAMIC extent to its original first terminator."""
import struct,sys
from pathlib import Path
b=bytearray(Path(sys.argv[1]).read_bytes())
u=lambda o:struct.unpack_from('<I',b,o)[0]
put=lambda o,n:struct.pack_into('<I',b,o,n)
ph,sh=u(28),u(32);pstride,pnum,sstride,snum=struct.unpack_from('<4H',b,42)
p,= [ph+i*pstride for i in range(pnum) if u(ph+i*pstride)==2]
s,= [sh+i*sstride for i in range(snum) if u(sh+i*sstride+4)==6]
start=u(p+4);size=u(p+16);assert start==u(s+16) and size==u(s+20)==u(p+20)
stop=next(i+8 for i in range(0,size,8) if u(start+i)==0)
assert stop<size and b[start+stop:start+size]==bytes(size-stop)
for off in (p+16,p+20,s+20):put(off,stop)
Path(sys.argv[2]).write_bytes(b)
print(f'PT_DYNAMIC and SHT_DYNAMIC at {start}, {size} -> {stop} bytes')
