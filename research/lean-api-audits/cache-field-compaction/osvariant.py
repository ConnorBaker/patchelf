from pathlib import Path
import struct
for label in ['equal','conflict']:
 d=bytearray(Path(label+'.src').read_bytes());sht,=struct.unpack_from('<Q',d,40);ph,=struct.unpack_from('<Q',d,32)
 pos=sht+41*64+44
 struct.pack_into('<QQ',d,sht+41*64+24,0,0)
 last=struct.unpack_from('<II6Q',d,ph+12*56);size=len(d)-last[2];va=last[3]+pos-last[2]
 struct.pack_into('<QQ',d,ph+12*56+32,size,size)
 struct.pack_into('<II6Q',d,ph+2*56,0x60000042,4,pos,va,va,1,1,1)
 Path('os-'+label+'.src').write_bytes(d)
