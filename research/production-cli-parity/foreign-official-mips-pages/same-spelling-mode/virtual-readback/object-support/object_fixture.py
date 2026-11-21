"""Place an ordinary named local STT_OBJECT on one byte of the elected path tag."""
from pathlib import Path
import struct
import sys

source, output = map(Path, sys.argv[1:])
b=bytearray(source.read_bytes())
offset=struct.unpack_from('<I',b,32)[0]
stride,count=struct.unpack_from('<HH',b,46)
sections=[struct.unpack_from('<10I',b,offset+i*stride) for i in range(count)]
syms=next(row for row in sections if row[1]==2)
strings=sections[syms[6]]
entries=list(range(syms[4],syms[4]+syms[5],syms[9]))
pos=next(p for p in entries if b[strings[4]+struct.unpack_from('<I',b,p)[0]:].startswith(b'__FRAME_END__\x00'))
assert b[pos+12]==1
name=strings[4]+struct.unpack_from('<I',b,pos)[0]
b[name:name+13]=b'tag_observer\x00'
idx,dyn=next((i,row) for i,row in enumerate(sections) if row[1]==6)
slot=next(p for p in range(dyn[4],dyn[4]+dyn[5],8) if struct.unpack_from('<I',b,p)[0]==15)
for delta,label in enumerate(['low','high']):
    t=bytearray(b)
    struct.pack_into('<II',t,pos+4,dyn[3]+slot-dyn[4]+delta,1)
    struct.pack_into('<H',t,pos+14,idx)
    (output/('object-'+label+'.elf')).write_bytes(t)
