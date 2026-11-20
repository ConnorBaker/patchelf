"""Give one existing section the Nix cache name through a relocated shstrtab."""
import struct
import sys
from pathlib import Path

original, destination = map(Path, sys.argv[1:])
data = bytearray(original.read_bytes())
assert data[:6] == b"\x7fELF\x01\x01"
table, = struct.unpack_from("<I", data, 32)
stride, count, names = struct.unpack_from("<HHH", data, 46)
assert names < count
name_row = table + stride * names
start, size = struct.unpack_from("<II", data, name_row + 16)
strings = data[start:start+size]
rows = [table + stride * i for i in range(count)]
target, = [row for row in rows if strings[struct.unpack_from("<I",data,row)[0]:].split(b"\0",1)[0] == b".eh_frame"]
new_table = strings + b".note.nixos.ldcache\0"
struct.pack_into("<I", data, target, len(strings))
struct.pack_into("<II", data, name_row + 16, len(data), len(new_table))
destination.write_bytes(data + new_table)
