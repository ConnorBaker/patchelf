from pathlib import Path
import sys,struct
s,root=map(Path,sys.argv[1:]);data=s.read_bytes()
ph=struct.unpack_from('<Q',data,32)[0];stride,n=struct.unpack_from('<HH',data,54)
i=next(i for i in range(n) if struct.unpack_from('<I',data,ph+i*stride)[0]==4)
for label,size in [('absent',0),('double',600),('partial',32)]:
    b=bytearray(data);start=2704 if label!='double' else 2688
    struct.pack_into('<II6Q',b,ph+i*stride,1,4,start,start,start,size,size,1)
    (root/(label+'.elf')).write_bytes(b)
