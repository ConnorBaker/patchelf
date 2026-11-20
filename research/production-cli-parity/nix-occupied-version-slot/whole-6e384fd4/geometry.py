"""Locate the file PHT and every LOAD which actually backs all its file bytes."""
from pathlib import Path
import json,struct,sys
root=Path(sys.argv[1])
result={}
for label in ['cpp','prior','final']:
 area=root/label
 if not area.is_dir(): continue
 cases={}
 for f in sorted(area.iterdir()):
  if not f.name.endswith('-plain-grow-stripped') and not f.name.endswith('-plain-grow') and not (f.name in ('opaque-stripped','double-note-stripped','valid-bti-stripped')):continue
  raw=f.read_bytes()
  ph=struct.unpack_from('<Q',raw,32)[0];stride,n=struct.unpack_from('<HH',raw,54)
  rows=[struct.unpack_from('<IIQQQQQQ',raw,ph+i*stride) for i in range(n)]
  length=stride*n
  mapped=[[i,p[3]+ph-p[2]] for i,p in enumerate(rows) if p[0]==1 and p[2]<=ph and ph+length<=p[2]+p[5]]
  declared=[[i,p[2],p[3],p[5],p[6]] for i,p in enumerate(rows) if p[0]==6]
  cases[f.name]=dict(phtOffset=ph,phtSize=length,backingFileLoadsAndVAs=mapped,ptPhdr=declared)
 result[label]=cases
(root/'geometry.json').write_text(json.dumps(result,indent=2)+'\n')
