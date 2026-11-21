"""Apply a one-byte observer ablation to the exact installed libzstd candidate output."""
from hashlib import sha256
from pathlib import Path
from struct import unpack_from
import sys

src, dst = map(Path, sys.argv[1:])
b = bytearray(src.read_bytes())
assert sha256(b).hexdigest() == 'c4127cd01cd9d5b1167fabfc7dd5dec3cada18e3b33aaf8dbbd39d3924cc3d28'
base, = unpack_from('<Q', b, 40)
stride, count = unpack_from('<HH', b, 58)
sections = [unpack_from('<IIQQQQIIQQ', b, base+i*stride) for i in range(count)]
sym = sections[24]
assert sym[1] == 2
field = sym[4]+60*sym[-1]
name, info, _, index, _, size = unpack_from('<IBBHQQ', b, field)
names = sections[sym[6]]
assert bytes(b[names[4]+name:names[4]+names[5]]).split(b'\0',1)[0] == b'zeroFilled.0'
assert info == 1 and size == 8 and sections[index][2]&2 and field+4 == 1050164
b[field+4] = 0
assert sha256(b).hexdigest() == '960fc4220161fcd28ff7e9a0e559cabc97807f8426f7eb1059cff25dd5473c81'
dst.write_bytes(b)
