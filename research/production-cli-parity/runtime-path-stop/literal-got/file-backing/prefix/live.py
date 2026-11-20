"""Make the exported read_marker itself read the witnessed rounded page prefix."""
import struct, sys
from pathlib import Path
src,out=map(Path,sys.argv[1:])
data=bytearray(src.read_bytes())
assert struct.unpack_from('<3I',data,0x1d4)==(0xf00000e0,0xf947ec00,0xd65f03c0)
struct.pack_into('<I',data,0x1d8,0x39400000 | (0x123 << 10)) # ldrb w0, [x0,#0x123]
out.write_bytes(data)
