"""Move only the declared NOTE origin or LOAD extent of the pinned i386 source."""
import hashlib
import struct
import sys
from pathlib import Path

source = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(source).hexdigest() == "341663d11f49f6d04c666c654cbe01345e6b7cdcf3ffdda4724baca569bd26a9"
programs, = struct.unpack_from("<I", source, 28)
stride, = struct.unpack_from("<H", source, 42)
assert struct.unpack_from("<I",source,programs+9*stride)[0] == 0x6474e552

def note(data, phys, addr):
    struct.pack_into("<8I", data, programs+9*stride, 4, phys, addr, addr, 16,16,4,4)

for name, offset in [("verneed-pointer",0x6fc8), ("versym-pointer",0x6fd8)]:
    data = bytearray(source)
    note(data, offset-0x3000, offset+0x4000)
    Path(name).write_bytes(data)

for offset in [0x5a0, 0x5b8, 0x5d0]:
    data = bytearray(source)
    struct.pack_into("<II", data, programs+3*stride+16, 0x620, 0x620)
    note(data, 0x1000+offset, 0x8000+offset)
    Path(f"slack-{offset:x}").write_bytes(data)
