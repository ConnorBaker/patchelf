"""Build a one-byte declared and loaded object from the canonical split-order source."""
from pathlib import Path
import struct, sys
def make(src, offset):
    b = bytearray(src)
    h = struct.unpack_from('<I', b, 32)[0]
    # The zero-size .mdebug.abi32 section can represent one nominal byte
    # outside mapped storage. Append that byte without disturbing any existing read.
    section = h + 36 * 40
    name, kind, _, _, _, old_size, *_ = struct.unpack_from('<10I', b, section)
    assert kind == 1 and old_size == 0
    addr = 0x400000 + offset
    struct.pack_into('<10I', b, section, name, 1, 2, addr, len(b), 1, 0, 0, 1, 0)
    b.append(src[offset])
    sym0 = struct.unpack_from('<I', b, h + 37 * 40 + 16)[0]
    sym = sym0 + 50 * 16    # __FRAME_END__, an original zero-length STT_OBJECT
    assert struct.unpack_from('<I', b, sym+8)[0] == 0 and b[sym+12] & 15 == 1
    struct.pack_into('<II', b, sym+4, addr, 1)
    struct.pack_into('<H', b, sym+14, 36)
    return b
if __name__ == '__main__':
    base, dest = map(Path, sys.argv[1:])
    for offset in [7, 8]:
        (dest/f'at{offset}').write_bytes(make(base.read_bytes(), offset))
