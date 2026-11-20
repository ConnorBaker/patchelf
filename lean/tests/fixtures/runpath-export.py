"""Give DT_SYMTAB its own mapped copy and vary the section symbol's name."""
from pathlib import Path
import struct
import sys

base, old = sys.argv[1:]
image = bytearray(Path(base + ".so").read_bytes())
section_table, = struct.unpack_from("<Q", image, 40)
stride, count, string_index = struct.unpack_from("<HHH", image, 58)
rows = [struct.unpack_from("<IIQQQQIIQQ", image, section_table + i * stride)
        for i in range(count)]
names = rows[string_index][4]


def section_name(row):
    start = names + row[0]
    return bytes(image[start:image.index(0, start)])


sections = {section_name(row): row for row in rows}
symbols = sections[b".dynsym"]
shadow = sections[b".data.rel.ro"]
dynamic = sections[b".dynamic"]
pool = sections[b".dynstr"]
sym_offset, sym_size = symbols[4:6]
assert sym_size == 2 * 24 and shadow[5] >= sym_size
strings = image[pool[4]:pool[4] + pool[5]]
name_word = sym_offset + 24  # st_name of the sole non-null symbol
name, = struct.unpack_from("<I", image, name_word)
old_start = strings.index(old.encode() + b"\0")
assert name == old_start + len(old) - len("path")
image[shadow[4]:shadow[4] + sym_size] = image[sym_offset:sym_offset + sym_size]
pointer, = (pos + 8 for pos in range(dynamic[4], dynamic[4] + dynamic[5], 16)
            if struct.unpack_from("<Q", image, pos)[0] == 6)  # DT_SYMTAB
struct.pack_into("<Q", image, pointer, shadow[3])
Path(base + "-same.so").write_bytes(image)

# Only the section view now calls the function "stub". The loaded view still
# calls it "path" and the hash table still registers that name.
stub = strings.index(b"stub\0")
assert name != stub and max(name, stub) < 256
struct.pack_into("<I", image, name_word, stub)
Path(base + "-split.so").write_bytes(image)
