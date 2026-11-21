"""Turn an unobserved original function into a newly declared object on the target only."""
from pathlib import Path
from hashlib import sha256
from struct import unpack_from
import sys

src, dst = map(Path,sys.argv[1:])
b = bytearray(src.read_bytes())
assert sha256(b).hexdigest() == 'c4127cd01cd9d5b1167fabfc7dd5dec3cada18e3b33aaf8dbbd39d3924cc3d28'
p, = unpack_from('<Q',b,40)
step, n = unpack_from('<HH',b,58)
sects = [unpack_from('<IIQQQQIIQQ',b,p+i*step) for i in range(n)]
tab = sects[24]
base = tab[4] + 26*tab[9]
name, info, visibility, owner, address, size = unpack_from('<IBBHQQ',b,base)
names = sects[tab[6]]
assert b[names[4]+name:].partition(b'\0')[0] == b'call_weak_fn'
assert (info,visibility,owner,address,size) == (2,0,11,0xdb20,20)
b[base+4] = 1
dst.write_bytes(b)
print(f'offset {base+4}, SHA-256 {sha256(b).hexdigest()}')
