from pathlib import Path
import struct,sys
src,d=map(Path,sys.argv[1:]);b=src.read_bytes();sh=struct.unpack_from('<Q',b,40)[0];slot=sh+31*64
for name,index,flag,area in [('above',39,64,None),('below',36,64,None),('absent',0,64,None),('erased',38,64,None),('opaque',39,0,None),('invalid',41,64,None),('equal',39,64,1),('conflict',39,64,0)]:
 out=bytearray(b);struct.pack_into('<Q',out,slot+8,flag);struct.pack_into('<I',out,slot+44,index)
 if area is not None:
  struct.pack_into('<QQ',out,slot+24,slot+44+area,1)
 (d/(name+'.src')).write_bytes(out)
