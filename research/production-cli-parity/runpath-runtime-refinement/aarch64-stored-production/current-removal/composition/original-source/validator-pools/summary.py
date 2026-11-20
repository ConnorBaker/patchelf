"""Join the numeric reader results with independently executed commands."""
import json,sys
from pathlib import Path
w=Path(sys.argv[1])
rows=json.load(open(w/'results.json'));roles=json.load(open(w/'roles.json'));summary={}
for label,line in rows.items():
 b=roles[label]['in'];record=summary[label]={'source':line['in'],'sourceExec':line['original']}
 def paths(refs):return [[t,bytes.fromhex(x).decode(errors='backslashreplace') if x is not None else None] for t,x in refs if t in (15,29)]
 for op in ('set','repeat','remove'):
  if op not in line:continue
  v=record[op]=line[op]
  if op not in roles[label]:continue
  a=roles[label][op]
  v['linked']=paths([r for s in a['section'] for r in s['linked']])
  v['named']=paths([r for s in a['section'] for pool in s['named'] for r in pool])
  v['runtime']=paths([r for p in a['program'] for r in p['refs']])
  def retained(d):return [(t,x) for p in d['program'] for t,x in p['refs'] if t not in (15,29)]
  v['symNamesUnchanged']=[x['symNames'] for x in b['program']]==[x['symNames'] for x in a['program']] if b['program'] else None
  v['nonpathRefsUnchanged']=retained(a)==retained(b) if b['program'] else None
print(json.dumps(summary,indent=2))
