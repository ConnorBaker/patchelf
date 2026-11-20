"""Challenge the two-byte layout against one elected opaque program's file payload."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser()
for arg in ('source','world','out'):
    p.add_argument('--' + arg, type=Path, required=True)
a=p.parse_args()
a.out.mkdir()
original=a.source.read_bytes()
row=64+6*56
assert struct.unpack_from('<I',original,row)[0]==0x6ffea000
size=67336
tag=64976
result={}
for label,offset in [('section-size-low',size),('section-size-high',size+1),
                     ('path-tag-low',tag),('path-tag-high',tag+1)]:
    before=bytearray(original)
    struct.pack_into('<Q', before,row+8,offset)
    struct.pack_into('<QQ', before,row+32,1,1)
    after=before.copy()
    after[tag]=29
    struct.pack_into('<Q',after,size,528)
    item={}
    for which,b in [('input',before),('witness',after)]:
        f=(a.out/(label+'-'+which)).resolve()
        f.write_bytes(b)
        f.chmod(0o755)
        q=subprocess.run([f,'--version'],cwd=a.world,env={'LC_ALL':'C','PATH':os.defpath},capture_output=True,timeout=10)
        item[which]=dict(payload=b[offset],code=q.returncode,stdout=q.stdout.decode().strip())
    result[label]=item
print(json.dumps(result,indent=2))
