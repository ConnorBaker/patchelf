from pathlib import Path
import struct
b=bytearray(Path('first').read_bytes())
sh=struct.unpack_from('<I',b,32)[0]
section=lambda i:sh+40*i
named=section(struct.unpack_from('<H',b,50)[0])
old,size=struct.unpack_from('<II',b,named+16)
s=b[old:old+size]
offset=len(b)
b+=s+b'.note.nixos.ldcache\0'
struct.pack_into('<II',b,named+16,offset,len(b)-offset)
struct.pack_into('<I',b,section(8),len(s))
Path('injected').write_bytes(b)
