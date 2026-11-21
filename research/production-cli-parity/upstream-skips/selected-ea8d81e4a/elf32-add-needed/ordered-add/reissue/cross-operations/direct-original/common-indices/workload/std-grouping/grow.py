import struct, sys
from pathlib import Path

def grow(source, count):
    b = bytearray(source)
    assert len(b) == 8328 and b[:6] == b'\x7fELF\x01\x01'
    old = 0x1f40
    new = old-8*count
    assert new >= 0x165c  # Between the declared .got file end and .dynamic start.
    # Every new row names libc.so.6 at index 74 in both pools.
    b[new:old] = struct.pack('<II', 1,74)*count
    ph = 52+6*32
    sh = 0xa90+17*40
    assert struct.unpack_from('<4I', b, ph+4) == (old,0x8002f40,0x8002f40,184)
    assert struct.unpack_from('<3I', b, sh+12) == (0x8002f40,old,184)
    addr = 0x8001000 + new
    size = 184+8*count
    struct.pack_into('<5I', b, ph+4, new,addr,addr,size,size)
    struct.pack_into('<3I', b, sh+12, addr,new,size)
    return b

if __name__ == '__main__':
    Path(sys.argv[3]).write_bytes(grow(Path(sys.argv[1]).read_bytes(),int(sys.argv[2])))
