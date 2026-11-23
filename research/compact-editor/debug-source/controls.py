from pathlib import Path
import struct

def dynamics(image):
    ph, = struct.unpack_from('<Q', image, 32)
    stride, count = struct.unpack_from('<HH', image, 54)
    for i in range(count):
        row = ph + i * stride
        if struct.unpack_from('<I', image, row)[0] == 2:
            return struct.unpack_from('<Q', image, row + 8)[0]
    raise ValueError('missing PT_DYNAMIC')

data = bytearray(Path('spare1').read_bytes())
pos = dynamics(data)
term = pos
while struct.unpack_from('<Q', data, term)[0] != 0:
    term += 16
struct.pack_into('<Q', data, term + 8, 0x5A5A)
struct.pack_into('<QQ', data, term + 16, 21, 0x1234)
Path('residual').write_bytes(data)

data = bytearray(Path('spare0').read_bytes())
struct.pack_into('<QQ', data, dynamics(data), 21, 0x707)
Path('present').write_bytes(data)

data = bytearray(Path('spare2').read_bytes())
pos = dynamics(data)
term = pos
while struct.unpack_from('<Q', data, term)[0] != 0:
    term += 16
# This second spare remains outside the published write. Its fake DEBUG and
# nonzero value are invisible to the stopped reader on both sides.
struct.pack_into('<QQ', data, term + 32, 21, 0xDEC0DE)
Path('dormant').write_bytes(data)

data = bytearray(Path('spare1').read_bytes())
pos = dynamics(data)
ph, = struct.unpack_from('<Q', data, 32)
stride, count = struct.unpack_from('<HH', data, 54)
for i in range(count):
    row = ph + i * stride
    kind, flags, off, _, _, length = struct.unpack_from('<II4Q', data, row)
    if kind == 1 and off <= pos and pos < off + length:
        struct.pack_into('<I', data, row + 4, flags & ~2)
Path('readonly').write_bytes(data)
