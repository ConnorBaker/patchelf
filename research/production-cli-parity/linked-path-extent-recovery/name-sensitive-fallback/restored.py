"""Construct the diagnostic rehome and restore the two source section spellings."""
import argparse
import hashlib
import struct
import subprocess
from pathlib import Path

def swap_names(raw):
    data = bytearray(raw)
    table, = struct.unpack_from('<Q', data, 40)
    stride, count, names_index = struct.unpack_from('<HHH', data, 58)
    names_pos, names_len = struct.unpack_from('<QQ', data, table + names_index * stride + 24)
    names = data[names_pos:names_pos + names_len]
    fields = {}
    for index in range(count):
        field = table + index * stride
        start, = struct.unpack_from('<I', data, field)
        spelling = bytes(names[start:names.index(0, start)])
        if spelling in (b'.dynstr', b'.DYNSTR'):
            assert spelling not in fields
            fields[spelling] = field
    first, second = fields[b'.dynstr'], fields[b'.DYNSTR']
    data[first:first + 4], data[second:second + 4] = data[second:second + 4], data[first:first + 4]
    return data

p = argparse.ArgumentParser()
for arg in ('source','cpp','out'):
    p.add_argument('--' + arg, type=Path, required=True)
a = p.parse_args()
a.out.mkdir()
source = a.source.read_bytes()
assert hashlib.sha256(source).hexdigest() == '38d93de3ae8d2d2e145d7a3fb9bcde052c8661f515e1e33a395a579bac8692c2'
normalized, moved, final = (a.out / n for n in ('normalized','moved','final'))
normalized.write_bytes(swap_names(source))
subprocess.run([a.cpp,'--no-clobber-old-sections','--set-rpath','GLIBCXX_3.4.32',
                '--output',moved,normalized], check=True)
final.write_bytes(swap_names(moved.read_bytes()))
final.chmod(0o755)
assert hashlib.sha256(final.read_bytes()).hexdigest() == '9739aa57a71d49105550e16bc0d0e836b480d8819ab5d5466423dfe9743919c4'
