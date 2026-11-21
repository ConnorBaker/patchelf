"""Produce whole and shortened PT_DYNAMIC extents around the same declared symbol."""
from pathlib import Path
from hashlib import sha256
from struct import unpack_from,pack_into
import sys

src, whole, shortened = map(Path,sys.argv[1:])
b = bytearray(src.read_bytes())
assert sha256(b).hexdigest() == 'c99a8db846910b85d244c5a4188d7a45a3fb93f07cb80c9a4c646a16d7a48bf7'
phbase,shbase = unpack_from('<QQ',b,32)
phstride,phnum,shstride,shnum = unpack_from('<HHHH',b,54)
sections = [unpack_from('<IIQQQQIIQQ',b,shbase+i*shstride) for i in range(shnum)]
tab, = [s for s in sections if s[1]==2]
sym = tab[4]+184*tab[9]
name,info,vis,owner,addr,size = unpack_from('<IBBHQQ',b,sym)
assert (info,vis,owner,addr,size)==(1,0,0xfff1,0x2fbb8,0)
dyn = sections[20]
assert (dyn[1],dyn[3],dyn[5])==(6,addr,0x240)
pack_into('<IBBHQQ',b,sym,name,info,2,20,addr,dyn[5])
whole.write_bytes(b)
p, = [phbase+i*phstride for i in range(phnum) if unpack_from('<I',b,phbase+i*phstride)[0]==2]
assert unpack_from('<Q',b,p+32)[0]==dyn[5]
pack_into('<Q',b,p+32,dyn[5]-16)
shortened.write_bytes(b)
