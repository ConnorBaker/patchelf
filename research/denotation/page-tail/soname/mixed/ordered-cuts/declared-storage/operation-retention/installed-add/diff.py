from pathlib import Path
import json,hashlib
d=Path(__file__).resolve().parent;rows=[]
for i in range(42):
 old=d/f'previous/{i}-old';new=d/f'previous/{i}-new'
 if not new.exists():continue
 a=old.read_bytes();b=new.read_bytes();p=[j for j,(l,r) in enumerate(zip(a,b)) if l!=r]
 slices=[]
 for n in p:
  if slices and slices[-1][1]==n:slices[-1][1]+=1
  else:slices.append([n,n+1])
 rows.append(dict(index=i,oldSize=len(a),newSize=len(b),mismatch=len(p),appended=len(b)-len(a),mismatchIntervals=len(slices),firstRanges=slices[:12],lastRanges=slices[-12:] if len(slices)>12 else [],
                  emittedZero=all(b[j]==0 for j in p)))
(d/'diffs.json').write_text(json.dumps(rows,indent=1))
