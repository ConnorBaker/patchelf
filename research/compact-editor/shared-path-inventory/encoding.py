"""Compare raw strings and decoded DWARF on the shared-rpath fixture: SOURCE EDIT DEST."""
from pathlib import Path
import struct, sys, zlib
from replay import LONG, NAME, sections
from comparison import dynamic

src, edit, dest = map(Path, sys.argv[1:])
b = bytearray(edit.read_bytes())
sh, stride, rows = sections(b)
names = rows[struct.unpack_from('<H', b, 62)[0]][4]
i, r = next((i,r) for i,r in enumerate(rows) if b.startswith(b'.debug_str\0', names+r[0]))
if not r[2] & 0x800:
    raw = bytes(b[r[4]:r[4]+r[5]])
    assert not r[2] & 2 and raw.startswith(NAME+b'\0')
    payload = struct.pack('<IIQQ',1,0,len(raw),r[8])+zlib.compress(raw,9)
    b[r[4]:r[4]+r[5]] = bytes(r[5])
    b.extend(bytes(-len(b)%8))
    struct.pack_into('<Q',b,sh+i*stride+8,r[2]|0x800)
    struct.pack_into('<QQ',b,sh+i*stride+24,len(b),len(payload))
    struct.pack_into('<Q',b,sh+i*stride+48,8)
    b.extend(payload)
else:
    before = src.read_bytes()
    def path_pos(data):
        _, words, header = dynamic(data)
        index, = struct.unpack_from('<Q',data,words[29][0])
        return struct.unpack_from('<Q',data,header+24)[0]+index
    pos, old = path_pos(before), LONG.encode()
    assert before.startswith(old+b'\0',pos) and b.startswith(old+b'\0',pos)
    assert b.startswith(old+b'__even_larger\0',path_pos(b))
    b[pos:pos+len(old)] = b'X'*len(old)
dest.write_bytes(b)
