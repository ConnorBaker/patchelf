"""Generate two independently mapped GNU NOTE sources from the stock shared-rpath DSO."""
import hashlib
from pathlib import Path
import runpy
import struct
import sys

inventory = runpy.run_path(str(Path(__file__).resolve().parents[2] / 'replay.py'))


def generate(source, directory):
    original = source.read_bytes()
    assert hashlib.sha256(original).hexdigest() == 'bfb2742116f67b71ee1ecbbcd1af9902220736dc4584e39096ed37125a330e13'
    shoff, stride, sections = inventory['sections'](original)
    index, = [i for i, row in enumerate(sections) if row[1] == 7]
    section = shoff + stride * index
    origin, length = sections[index][4:6]
    phoff, = struct.unpack_from('<Q', original, 32)
    width, count = struct.unpack_from('<HH', original, 54)
    segment, = [p for p in range(phoff, phoff + width * count, width)
                if struct.unpack_from('<I', original, p)[0] == 4]
    first, _, _, _, _ = inventory['pool'](source)
    for end in (first - 1, first + 3):
        data = bytearray(original)
        # Keep the named build ID in a separate nonallocated section, including its section symbol.
        struct.pack_into('<QQQ', data, section + 8, 0, 0, len(data))
        data.extend(original[origin:origin + length])
        for row in (s for s in sections if s[1] in (2, 11)):
            for pos in range(row[4], row[4] + row[5], row[9]):
                if struct.unpack_from('<H', data, pos + 6)[0] == index:
                    assert data[pos + 4] & 15 == 3 and struct.unpack_from('<Q', data, pos + 8)[0] == origin
                    struct.pack_into('<Q', data, pos + 8, 0)
        # Both program readers get a complete GNU descriptor. One nominal-only byte differs.
        struct.pack_into('<I', data, origin + 4, end - origin - 16)
        nominal = len(data)
        data.extend(data[origin:end])
        data[nominal + length] = 0xaa
        struct.pack_into('<Q', data, segment + 8, nominal)
        struct.pack_into('<QQ', data, segment + 32, end - origin, end - origin)
        (directory / f'note-{end:x}').write_bytes(data)


if __name__ == '__main__':
    generate(*map(Path, sys.argv[1:]))
