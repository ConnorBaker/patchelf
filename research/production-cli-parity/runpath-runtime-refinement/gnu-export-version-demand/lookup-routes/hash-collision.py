from pathlib import Path
import struct,sys
src,out=map(Path,sys.argv[1:]);b=bytearray(src.read_bytes())
w=lambda off,v:struct.pack_into('<I',b,off,v)
h=lambda off,v:struct.pack_into('<H',b,off,v)
assert struct.unpack_from('<I',b,0x2f84)[0]==14
w(0x2f90,24);w(0x2f8c,0x2ed8);w(0x2fa4,0x300);w(0x2fcc,0x700)
w(52+16,0x900);w(52+20,0x900)
b[0x300:0x300+16*41]=bytes(16*41);b[0x700:0x700+82]=bytes(82)
b[0x300+14*16:0x300+15*16]=b[0x14c+3*16:0x14c+4*16]
h(0x700+14*2,14)
w(0x2ed8,1);w(0x2edc,41);w(0x2ee0,40);w(0x2ee4+14*4,0);w(0x2ee4+31*4,0)
assert 0x2ee4+40*4==0x2f84
out.write_bytes(b)
