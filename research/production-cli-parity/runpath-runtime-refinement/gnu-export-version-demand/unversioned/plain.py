"""Introduce an ordered lookup overlap into an unversioned linker output."""
from pathlib import Path
import sys, struct
source, output = map(Path, sys.argv[1:])
b = bytearray(source.read_bytes())
read = lambda o: struct.unpack_from('<I', b, o)[0]
write = lambda o, n: struct.pack_into('<I', b, o, n)
sections = [read(32)+40*i for i in range(struct.unpack_from('<H',b,48)[0])]
assert all(read(row+4) not in (0x6ffffffd,0x6ffffffe,0x6fffffff) for row in sections)
dyn = read(next(o for o in sections if read(o+4)==6)+16)
fields = {read(o):o+4 for o in range(dyn,dyn+64,8)}
pool = read(fields[5])
needed = read(fields[1])
text = b[pool:pool+read(fields[10])]
assert text[needed:].startswith(b'old.so\0')
replace = text.index(b'V2\0')
assert replace != needed and min(needed, replace)>0 and max(needed, replace)<40
sym = read(fields[6])
answer = next(b[sym+16*i:sym+16*(i+1)] for i in range(4) if read(sym+16*i)==text.index(b'answer\0'))
b[0x300:0x300+41*16]=bytes(41*16)
for slot, address in [(needed,0x1000),(replace,0x1006)]:
  dest=0x300+16*slot; b[dest:dest+16]=answer;write(dest+4,address)
write(fields[6],0x300);write(52+16,0x900);write(52+20,0x900)
# Both bucket paths reach both definitions after the edit. Only order changes.
chains = fields[1]-40*4
header = chains-4*4
for i,n in enumerate((2,41,40,replace)):write(header+4*i,n)
write(chains+4*replace,needed);write(chains+4*needed,0)
write(fields[4],header)
output.write_bytes(b)
