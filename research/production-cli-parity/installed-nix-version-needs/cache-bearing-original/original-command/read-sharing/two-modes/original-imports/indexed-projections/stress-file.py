"""Append zero-count GNU version-need sections to a little-endian ELF64 input."""
import struct,sys
from pathlib import Path
base,out,n=sys.argv[1:];n=int(n); b=bytearray(Path(base).read_bytes())
assert b[:6]==b'\x7fELF\x02\x01'
off=struct.unpack_from('<Q',b,40)[0]; size,count=struct.unpack_from('<HH',b,58);assert size==64 and count<n<=65535
old=b[off:off+size*count]; idx=next(i for i in range(count) if struct.unpack_from('<I',old,i*64+4)[0]==0x6ffffffe)
row=bytearray(old[idx*64:(idx+1)*64]);struct.pack_into('<I',row,44,0)
while len(b)%8:b.append(0)
struct.pack_into('<Q',b,40,len(b));struct.pack_into('<H',b,60,n)
b+=old+row*(n-count);Path(out).write_bytes(b)
