"""Vary validated header fields, physical prefix availability and nominal mapped extent independently."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import struct
import subprocess

ap=argparse.ArgumentParser(description=__doc__)
for key in ('source','out','lake','mathlib','old-imports','new-imports'):
    ap.add_argument('--'+key,required=True,type=Path)
a=ap.parse_args()
data=a.source.read_bytes()
assert hashlib.sha256(data).hexdigest()=='751a888bc97111bf78c408076c2617df151f91e4c7eca129df75cc3b4687f7e4'
out=a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
cases={'invalid-first':(1,12,1,0),'invalid-first-huge-bloom':(1,12,0xffffffff,0),
       'shift-huge-buckets':(0xffffffff,1,1,32),'huge-buckets':(0xffffffff,1,1,0),
       'huge-bloom':(1,1,0xffffffff,0),'available-64KiB':(1,12,8192,0),
       'available-512KiB':(1,12,65536,0),'available-valid-header-64KiB':(1,1,8192,0)}
for name,header in cases.items():
    blob=bytearray(data)
    if name.startswith('available-'):
        blob.extend(bytes(header[2]*8))
    struct.pack_into('<IIII',blob,73728,*header)
    (out/name).write_bytes(blob)
result={}
for name,imports in [('old',a.old_imports),('new',a.new_imports)]:
    env={k:os.environ[k] for k in ('HOME','PATH','LANG','TMPDIR') if k in os.environ}
    env['LEAN_PATH']=str(imports.resolve())
    reader=Path(__file__).resolve().parent/'ErrorOrderMain.lean'
    proc=subprocess.run([a.lake.resolve(),'env','lean','--run',reader,*(out/n for n in cases)],
                        cwd=a.mathlib.resolve(),env=env,timeout=180,capture_output=True,text=True,check=True)
    result[name]=proc.stdout.replace(str(out)+'/','').splitlines()
print(json.dumps(result,indent=2))
