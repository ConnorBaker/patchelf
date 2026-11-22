"""Make two-SONAME forms of the opposing path-placement observations."""
from pathlib import Path
import struct
import sys
import tarfile

def make(dest):
    with tarfile.open(Path(__file__).resolve().parents[1] / 'fixtures.tar.gz') as archive:
        src = bytearray(archive.extractfile('duplicate').read())
    dynamic = 0x198
    assert struct.unpack_from('<4Q', src, dynamic + 32) == (16, 0, 15, 29)
    struct.pack_into('<4Q', src, dynamic + 32, 15, 29, 16, 29)
    for name, cell in [('twice-tail',dynamic + 40), ('twice-early',dynamic + 48)]:
        b = bytearray(src)
        sym = 0xf0 + 24
        b[sym + 4] = 17
        struct.pack_into('<HQQ', b, sym + 6, 8, 0x400000 + cell, 1)
        f = dest / name
        f.write_bytes(b)
        f.chmod(0o755)

if __name__ == '__main__':
    make(Path(sys.argv[1]))
