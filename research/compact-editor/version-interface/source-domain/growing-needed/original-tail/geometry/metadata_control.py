"""Give the source's unallocated .comment section an independent view of the PHT."""
from pathlib import Path
import struct
import sys

def expose_pht(src: bytes) -> bytes:
    b = bytearray(src)
    assert b[4:6] == bytes((2, 1))
    ph, sh = struct.unpack_from("<QQ", b, 32)
    phent, phnum, shent, shnum, shstr = struct.unpack_from("<5H", b, 54)
    strpos = struct.unpack_from("<Q", b, sh + shstr * shent + 24)[0]
    for i in range(shnum):
        row = sh + i * shent
        name, tag = struct.unpack_from("<II", b, row)
        if b[strpos+name:strpos+name+9] == b".comment\0":
            assert tag == 1
            struct.pack_into("<QQQ", b, row + 16, ph, ph, phent * phnum)
            return bytes(b)
    raise AssertionError("no .comment")

if __name__ == "__main__":
    src, out = map(Path, sys.argv[1:])
    out.write_bytes(expose_pht(src.read_bytes()))
