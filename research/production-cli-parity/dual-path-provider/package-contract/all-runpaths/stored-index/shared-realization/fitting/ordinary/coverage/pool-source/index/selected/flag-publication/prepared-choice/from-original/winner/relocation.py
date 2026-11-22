from pathlib import Path
import struct,sys
def alter(original):
 data=bytearray(original)
 def read(fmt,p):return struct.unpack_from('<'+fmt,data,p)[0]
 sh=read('Q',40);width=read('H',58);count=read('H',60);names=sh+read('H',62)*width
 pool=read('Q',names+24)
 for j in range(count):
  row=sh+j*width;start=pool+read('I',row)
  if data[start:data.index(0,start)]==b'.rela.dyn':
   where=read('Q',row+24)+16;data[where]^=1;return bytes(data),where
 raise ValueError('no .rela.dyn')
if __name__=='__main__':
 a,b=map(Path,sys.argv[1:]);out,k=alter(a.read_bytes());b.write_bytes(out);print(k)
