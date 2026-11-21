from pathlib import Path
import struct
def extents(original, directory):
 data=original.read_bytes()
 for name,sizes in [('200-200-200',(200,200,200)),('208-240-200',(208,240,200))]:
  b=bytearray(data)
  ph,sh=struct.unpack_from('<II',b,28)
  pe,pn,se,sn=struct.unpack_from('<HHHH',b,42)
  pp,=[ph+pe*i for i in range(pn) if struct.unpack_from('<I',b,ph+i*pe)[0]==2]
  ss,=[sh+se*i for i in range(sn) if struct.unpack_from('<I',b,sh+i*se+4)[0]==6]
  for pos,value in zip([pp+16,pp+20,ss+20],sizes):struct.pack_into('<I',b,pos,value)
  (directory/name).write_bytes(b)
if __name__=='__main__':extents(Path('source.elf'),Path('.'))
