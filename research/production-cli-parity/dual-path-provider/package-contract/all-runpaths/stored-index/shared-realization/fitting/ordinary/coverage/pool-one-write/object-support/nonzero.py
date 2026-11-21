"""Independent package-reader control, based on sorted equal-row alternate."""
from pathlib import Path
import struct
b=bytearray(Path('ordered-equal').read_bytes())
sh=struct.unpack_from('<Q',b,40)[0]
w,n=struct.unpack_from('<HH',b,58)
def sec(i):
    return struct.unpack_from('<IIQQQQIIQQ',b,sh+i*w)
syms=sec(25)
assert syms[1]==2 and sec(24)[1]==1 and sec(24)[5]>=4
s=syms[4]+114*syms[-1]
assert struct.unpack_from('<HQQ',b,s+6)==(14,0x18d00,1152)
# Narrow the synthetic RW overlap by its first page. Its remaining pages keep
# the exact same memory-to-file displacement; unrelated .rodata objects now
# continue to read the real .rodata before the RX mapping starts.
ph=struct.unpack_from('<Q',b,32)[0]
pw,pn=struct.unpack_from('<HH',b,54)
rw,=[i for i in range(ph, ph+pw*pn, pw) if struct.unpack_from('<IIQQ',b,i)==(1,6,0x1b000,0x18000)]
struct.pack_into('<QQQQQ',b,rw+8,0x1c000,0x19000,0x19000,0x4000,0x4000)
va=0x1cbb8
# A separately declared four-byte STT_OBJECT in an allocated .comment owner;
# its runtime windows are the first DT_NEEDED tag at the two elected origins.
struct.pack_into('<Q',b,sh+24*w+8,sec(24)[2]|2)
struct.pack_into('<Q',b,sh+24*w+16,va)
struct.pack_into('<HQQ',b,s+6,24,va,4)
ss=syms[4]+24*syms[-1]
assert b[ss+4]%16==3 and struct.unpack_from('<H',b,ss+6)[0]==24
struct.pack_into('<Q',b,ss+8,va)
assert b[0x1cbb8:0x1cbbc]==b[0x1fbb8:0x1fbbc]==b'\x01\0\0\0'
Path('nonzero').write_bytes(b)
