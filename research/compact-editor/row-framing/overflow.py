"""Place the GNU fixture's PT_INTERP at a present, page-congruent high address."""
from pathlib import Path
import struct

image = bytearray(Path("guest").read_bytes())
file_offset = 0x1FFFC
address = 2**64 - 4
size = 43
path = bytes(image[456:456 + size])
image.extend(bytes(file_offset + size - len(image)))
image[file_offset:] = path
# Keep first PT_INTERP. Reuse the last PHDR slot (old GNU_RELRO) for a readable LOAD.
for ordinal, kind in [(1, 3), (6, 1)]:
    struct.pack_into("<IIQQQQQQ", image, 64 + ordinal * 56,
                     kind, 4, file_offset, address, address, size, size, 1)

section_table, = struct.unpack_from("<Q", image, 40)
count, = struct.unpack_from("<H", image, 60)
for ordinal in range(count):
    row = section_table + ordinal * 64
    offset, = struct.unpack_from("<Q", image, row + 24)
    if offset == 456:
        struct.pack_into("<QQ", image, row + 16, address, file_offset)
Path("overflow").write_bytes(image)
