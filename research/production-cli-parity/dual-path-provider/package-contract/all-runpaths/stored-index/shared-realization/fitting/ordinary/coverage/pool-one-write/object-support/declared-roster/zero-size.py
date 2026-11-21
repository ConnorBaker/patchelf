"""Retype the zero-sized, local static symbol denoting the moved dynstr section."""
from pathlib import Path
from hashlib import sha256
from struct import unpack_from
import sys

src, dst = map(Path,sys.argv[1:])
b = bytearray(src.read_bytes())
assert sha256(b).hexdigest() == 'c99a8db846910b85d244c5a4188d7a45a3fb93f07cb80c9a4c646a16d7a48bf7'
base, = unpack_from('<Q',b,40)
stride, count = unpack_from('<HH',b,58)
sections = [unpack_from('<IIQQQQIIQQ',b,base+i*stride) for i in range(count)]
table, = [s for s in sections if s[1]==2]
sym = table[4]+4*table[9]
_, info, vis, owner, addr, size = unpack_from('<IBBHQQ',b,sym)
assert (info,vis,owner,addr,size) == (3,0,4,0x1a10,0)
b[sym+4] = 1
dst.write_bytes(b)
print(f'offset {sym+4}, SHA-256 {sha256(b).hexdigest()}')
