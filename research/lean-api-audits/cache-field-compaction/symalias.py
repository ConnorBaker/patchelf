import struct
from pathlib import Path
for name,symbolshift in [('index',6),('name',0),('adjacent',7)]:
 b=bytearray(Path('os-equal.src').read_bytes());sht,=struct.unpack_from('<Q',b,40);pos=sht+41*64+44
 # Replace just static table geometry; the overlapping row is its second ordinal.
 ent=sht+36*64
 struct.pack_into('<QQ',b,ent+24,pos-symbolshift-24,48)
 struct.pack_into('<I',b,ent+44,2)
 Path('symbol-'+name+'.src').write_bytes(b)
