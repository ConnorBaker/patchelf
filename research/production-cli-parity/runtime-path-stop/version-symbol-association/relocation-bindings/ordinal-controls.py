"""Vary r_info on the two real PLT records, retaining the original ELF otherwise."""
import json
import re
from pathlib import Path
import struct
import subprocess
import sys

source, out, lean = map(Path, sys.argv[1:4])
out.mkdir(exist_ok=True)
data = source.read_bytes()
phoff, = struct.unpack_from('<Q', data, 32)
stride, count = struct.unpack_from('<HH', data, 54)
programs = [struct.unpack_from('<II6Q', data, phoff + i * stride) for i in range(count)]
dynamic, = [p for p in programs if p[0] == 2]
tags = dict(struct.iter_unpack('<QQ',data[dynamic[2]:dynamic[2]+dynamic[5]]))
table = tags[23]
owner, = [p for p in programs if p[0] == 1 and p[3] <= table < p[3]+p[5]]
start = owner[2]+table-owner[3]
assert tags[2] == 48 and tags[20] == 7
result = {}
for name,kind,sym in [('duplicate',1026,1), ('none',0,2),('none256',256,2),('relative',1027,2),('irelative',1032,2),('zero',1026,0)]:
    edited=bytearray(data)
    struct.pack_into('<Q',edited,start+24+8,(sym<<32)|kind)
    dest=out/(name+'.so')
    dest.write_bytes(edited)
    got=subprocess.check_output([lean,'--run','Uses.lean',dest],text=True)
    expected=2 if name=='duplicate' else 1
    assert len(re.findall(rf'(?:true|false),\s*{expected},\s*{expected},', got))==10,got[:300]
    if name=='duplicate': assert got.count('"anchor"')==20
    result[name]=dict(role=23,type=kind,ordinal=sym,observed=expected,worlds=10)
print(json.dumps(result,indent=2))
