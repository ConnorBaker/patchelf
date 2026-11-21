from pathlib import Path
import struct
b=bytearray(Path('base.elf').read_bytes()); u=lambda o:struct.unpack_from('<I',b,o)[0]
ph,sh=u(28),u(32);ps,np,ss,ns=struct.unpack_from('<4H',b,42)
p,=[ph+i*ps for i in range(np) if u(ph+i*ps)==2]
s,=[sh+i*ss for i in range(ns) if u(sh+i*ss+4)==6]
for f,m,n in [(200,200,200),(208,240,200),(208,208,208),(208,240,208)]:
 for o,x in zip([p+16,p+20,s+20],[f,m,n]):struct.pack_into('<I',b,o,x)
 Path(f'{f}-{m}-{n}').write_bytes(b)
