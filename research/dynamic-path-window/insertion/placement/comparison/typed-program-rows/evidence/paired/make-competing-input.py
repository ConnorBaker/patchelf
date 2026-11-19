#!/usr/bin/env python3
"""Preserve unusual, untouched GNU_STACK raw fields in a valid research source."""
from pathlib import Path
import argparse,hashlib,struct
p=argparse.ArgumentParser(description=__doc__);p.add_argument('input',type=Path);p.add_argument('output',type=Path);a=p.parse_args();data=bytearray(a.input.read_bytes())
assert hashlib.sha256(data).hexdigest()=='a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635'
phoff=struct.unpack_from('<Q',data,32)[0];phnum=struct.unpack_from('<H',data,56)[0];indices=[i for i in range(phnum)if struct.unpack_from('<I',data,phoff+56*i)[0]==0x6474e551];assert len(indices)==1
at=phoff+56*indices[0];struct.pack_into('<I',data,at+4,0x80000006);struct.pack_into('<Q',data,at+24,0xfedcba9876543210);struct.pack_into('<Q',data,at+48,64)
with a.output.open('xb')as f:f.write(data)
print(hashlib.sha256(data).hexdigest())
