"""Build the section-number and changed-link controls for the two real readers."""
import argparse
import hashlib
import struct
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("variant", choices=["renumber", "link-24", "link-25", "link-26"])
parser.add_argument("source", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
data = bytearray(args.source.read_bytes())
section_base, = struct.unpack_from("<Q", data, 40)
width, count = struct.unpack_from("<HH", data, 58)
assert width == 64 and count > 26
at = lambda i: section_base + i * width
if args.variant == "renumber":
    assert hashlib.sha256(data).hexdigest() == "2c292df6895e183723625e3d5622e5aab34df0a57d94269330a7c4ff087e655b"
    first, second = at(4), at(24)
    data[first:first+width], data[second:second+width] = data[second:second+width], data[first:first+width]
    for i in range(count):
        field = at(i) + 40
        link, = struct.unpack_from("<I", data, field)
        if link in (4, 24):
            struct.pack_into("<I", data, field, 28 - link)
else:
    assert struct.unpack_from("<II", data, at(17) + 4)[0] == 6
    assert struct.unpack_from("<I", data, at(17) + 40)[0] == 4
    struct.pack_into("<I", data, at(17) + 40, int(args.variant[5:]))
args.output.write_bytes(data)
