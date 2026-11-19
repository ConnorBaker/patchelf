"""Compare upstream's physical SHT_DYNAMIC scan with the active runtime prefix."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

oracle, inserted, work = map(Path, sys.argv[1:])
work.mkdir(exist_ok=False)
def digest(data): return hashlib.sha256(data).hexdigest()
def rows(b):
    h = struct.unpack_from('<16sHHIQQQIHHHHHH', b)
    programs = [struct.unpack_from('<IIQQQQQQ', b, h[5]+i*h[9]) for i in range(h[10])]
    dyn, = (p for p in programs if p[0] == 2)
    active = []
    for at in range(dyn[2], dyn[2] + dyn[5], 16):
        tag, value = struct.unpack_from('<QQ', b, at)
        if not tag: break
        active.append((tag, value))
    poolva, = (v for tag, v in active if tag == 5)
    pool, = {p[2]+poolva-p[3] for p in programs if p[0]==1 and p[3]<=poolva<p[3]+p[5]}
    def read(v):
        start=pool+v
        return b[start:b.index(0,start)].decode()
    paths = [read(v) for tag,v in active if tag==29]
    needs = [read(v) for tag,v in active if tag==1]
    return dyn[2], active, paths, needs

data=inserted.read_bytes()
assert digest(data)=='14ed6d1ce4c33f48ed9c0afe6dfe567b3cbb21ec07835fa9b951132ac3beb24e'
assert digest(oracle.read_bytes())=='6e39385c169104ed8781844a983bc5503ecf03e8ab206b86507785e71f61c5f8'
base, full, paths, needs = rows(data)
assert len(full)==26 and paths==['/example'] and needs==['shared']
outputs = []
for hidden, expected in [(False,'ad6de1374d8bee2bd291e65963fc0d3a42379fe5b32e325e86e57178585e6b76'),
                         (True,'b6a499c4f41350181cc4722e825cfd07a156f131f307be6bc2cedfe4f4f971e9')]:
    src=bytearray(data)
    struct.pack_into('<QQ',src,base+24*16,0,0)
    if hidden:
        struct.pack_into('<QQ',src,base+25*16,1,full[0][1]+1)
    _, actual, paths, needs = rows(src)
    assert actual==full[:24] and paths==['/example'] and needs==['shared']
    case=work/('after-null-needed' if hidden else 'no-alias')
    case.write_bytes(src)
    out=case.with_suffix('.out')
    assert not Path('/example').exists()
    subprocess.run([oracle,'--shrink-rpath','--output',out,case],env={'LC_ALL':'C'},check=True)
    assert not Path('/example').exists() and case.read_bytes()==src
    b=out.read_bytes()
    _, active, newpaths, newneeds=rows(b)
    assert digest(b)==expected and len(active)==24 and newpaths==[''] and newneeds==['shared']
    outputs.append(dict(input_sha256=digest(src), hidden_after_first_null=hidden, output_sha256=digest(b),
                        output_size=len(b), input_live_rows=len(actual), output_live_rows=len(active),
                        input_runpath=paths,output_runpath=newpaths,input_needed=needs,output_needed=newneeds,
                        output_raw_example_occurrences=b.count(b'/example\0')))
print(json.dumps(outputs,indent=2))
