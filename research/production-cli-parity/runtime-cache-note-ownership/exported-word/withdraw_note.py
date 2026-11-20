"""Reproduce the single-record alternative on the upstream path-edited fixture."""
import argparse
import hashlib
import struct
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("upstream_output", type=Path)
parser.add_argument("destination", type=Path)
args = parser.parse_args()
data = bytearray(args.upstream_output.read_bytes())
expected = "faa0394119f6b65883f1b2584a1ddd7f5c839a18056d59575f080296a4d99bd7"
assert hashlib.sha256(data).hexdigest() == expected
table, = struct.unpack_from("<Q", data, 32)
stride, count = struct.unpack_from("<HH", data, 54)
watch = 0x30008
selected = []
for index in range(count):
    row = table + index * stride
    kind, _, file_offset, address, _, file_size, _, _ = struct.unpack_from("<IIQQQQQQ", data, row)
    if kind == 4 and address <= watch and watch + 4 <= address + file_size:
        selected.append((row, file_offset, file_size))
(row, note, extent), = selected
name_size, descriptor_size, _ = struct.unpack_from("<III", data, note)
name = note + 12
descriptor = name + ((name_size + 3) // 4) * 4
end = descriptor + descriptor_size
assert data[name:name + name_size] == b"NixOS\0"
assert (end + 3) // 4 * 4 == note + extent
struct.pack_into("<I", data, row, 0)
data[descriptor:end] = bytes(descriptor_size)
assert hashlib.sha256(data).hexdigest() == "2bfe3b676f37eb094fbc982ea1004143fb6627d642b4ba9239f1c65df8e5a469"
with args.destination.open("xb") as output:
    output.write(data)
