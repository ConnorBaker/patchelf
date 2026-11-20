from pathlib import Path
import sys,struct
src,g=map(Path,sys.argv[1:]);b=src.read_bytes();ph,sh=struct.unpack_from('<QQ',b,32);ps,n=struct.unpack_from('<HH',b,54);rows=[struct.unpack_from('<II6Q',b,ph+i*ps) for i in range(n)];idx=next(i for i,r in enumerate(rows) if r[0]==0x6474e551)
for name,shift in [('prog-equal',1),('prog-conflict',0)]:
 out=bytearray(b);area=sh+31*64+44+shift;load=next(r for r in rows if r[0]==1 and r[2]<=area<r[2]+r[5]);va=load[3]+area-load[2]
 struct.pack_into('<II6Q',out,ph+idx*ps,0x60000042,4,area,va,va,1,1,1)
 (g/(name+'.src')).write_bytes(out)
