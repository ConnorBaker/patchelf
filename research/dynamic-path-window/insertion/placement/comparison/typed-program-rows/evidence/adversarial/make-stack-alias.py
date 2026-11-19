#!/usr/bin/env python3
"""Bounded source-profile fixture: selected GOT0 aliases an otherwise unelected PHT p_paddr."""
import argparse,pathlib,hashlib,struct
p=argparse.ArgumentParser(description=__doc__);p.add_argument('original',type=pathlib.Path);p.add_argument('output',type=pathlib.Path);a=p.parse_args()
b=a.original.read_bytes();assert hashlib.sha256(b).hexdigest()=='a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635';assert a.original.resolve()!=a.output.resolve()
h=struct.unpack_from('<16sHHIQQQIHHHHHH',b);assert h[5]==64 and h[9]==56 and h[10]==7
shoff=h[6];r=struct.unpack_from('<IIQQQQIIQQ',b,shoff+h[13]*64);names=b[r[4]:r[4]+r[5]]
indices=[i for i in range(h[12]) if names[struct.unpack_from('<I',b,shoff+i*64)[0]:].split(b'\0')[0]==b'.got'];assert len(indices)==1
out=bytearray(b);at=h[5]+5*56+24
for delta,value in [(16,at),(24,at),(32,8)]:struct.pack_into('<Q',out,shoff+indices[0]*64+delta,value)
struct.pack_into('<Q',out,at,130528)
assert hashlib.sha256(out).hexdigest()=='282a9ce713f1bcbe91c149c1f7226cd4d034ff377ea1e89b8bb62abbbcc31cf0'
with a.output.open('xb') as f:f.write(out)
print(hashlib.sha256(out).hexdigest())
