"""Derive section-only read cases from exactly the same table bytes."""
from pathlib import Path
import json,sys,struct,hashlib
root=Path(sys.argv[1]);dest=root/'linked';dest.mkdir(exist_ok=True)
cases=json.loads((root/'fixtures/cases.json').read_text())
for label,c in cases.items():
 hashes=[]
 for alt in [0,1]:
  b=bytearray((root/'fixtures'/f'{label}.{alt}').read_bytes());sht=len(b)
  struct.pack_into('<I',b,120,0);struct.pack_into('<Q',b,40,sht);struct.pack_into('<HH',b,60,3,1)
  b+=bytes(64)+b[176:240]+struct.pack('<II6QII',0,6,0,0,256,c['width'],1,0,8,16)
  (dest/f'{label}.{alt}').write_bytes(b);hashes.append(hashlib.sha256(b).hexdigest())
 c['sha256']=hashes
(dest/'cases.json').write_text(json.dumps(cases,indent=2)+'\n')
