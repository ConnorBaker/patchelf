from pathlib import Path
from struct import unpack_from, pack_into
src=Path('data/ordinary').read_bytes()
def word(b,i):
    return unpack_from('<I',b,i)[0]
def rows(b):
    return range(word(b,28),word(b,28)+32*unpack_from('<H',b,44)[0],32)
for name,sz in [('below',0x9d7),('equal',0x9d8),('above',0x9d9),('unaltered',0xb70)]:
    b=bytearray(src)
    for p in rows(b):
        if word(b,p)==0x6474e552 or word(b,p)==1 and word(b,p+4)==0x490:
            pack_into('<I',b,p+20,sz)
    Path('data',name).write_bytes(b)
