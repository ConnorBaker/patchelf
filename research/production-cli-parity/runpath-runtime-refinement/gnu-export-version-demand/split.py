from pathlib import Path
import struct,sys
def split(src,spare):
 orig=Path(src).read_bytes()
 b=bytearray(0x6000)+orig[0x3000:]
 b[:0x3000]=orig[:0x3000]
 g=lambda k:struct.unpack_from('<I',b,k)[0]
 w=lambda k,x:struct.pack_into('<I',b,k,x)
 old=0x2f78;new=0x2fe8;n=96
 oldsh=g(32);w(32,oldsh+0x3000)
 for j in range(struct.unpack_from('<H',b,48)[0]):
  h=g(32)+40*j
  if g(h+4)==6:w(h+12,new);w(h+16,new);w(h+20,n)
  elif g(h+16)>=0x3000:w(h+16,g(h+16)+0x3000)
 b[new:new+n]=orig[old:old+n]
 for j in range(n//8):
  if g(new+j*8)==0x6ffffff0:w(new+j*8+4,new+6)
 assert g(new+12)==14
 pt=g(28)
 s=pt+32*3
 w(s+16,new+n-old);w(s+20,new+n-old)
 s+=32
 struct.pack_into('<8I',b,s,2,new,new,new,n,n,6,4)
 struct.pack_into('<8I',b,s+32,1,0x5ff0,0x3ff0,0x3ff0,16,16,6,4096)
 b[0x5000:0x6000]=b[0x3000:0x4000]
 if spare:b[0x1be:0x1c8]=b[new+6:new+16]
 return b
if __name__=='__main__':Path(sys.argv[2]).write_bytes(split(sys.argv[1],sys.argv[3]=='yes'))
