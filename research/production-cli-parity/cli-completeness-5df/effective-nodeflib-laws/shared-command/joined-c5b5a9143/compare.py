from pathlib import Path
import gzip,json,hashlib
D=Path(__file__).parent;old=json.load(gzip.open(D/'previous-lower.json.gz'));low=json.load(gzip.open(D/'lower.json.gz'));changed=[k for k,r in low.items() if k not in old or r['source']!=old[k]['source']];artifact=[k for k,r in low.items() if k not in old or r['artifact']!=old[k]['artifact']];answer={'source_changed_lower':changed,'artifact_changed_lower':artifact,'families':{}}
for n in ['public','cache','retry']:
 a=json.load(gzip.open(D/n/'bindings.json.gz'));before=json.load(gzip.open(D/n/'previous.json.gz'));rev=set(changed)
 while True:
  nxt=rev|{k for k,r in a.items() if any(d in rev for d in r['deps'])}
  if nxt==rev:break
  rev=nxt
 ups=[k for k in a if k not in low];answer['families'][n]={'upper':len(ups),'causal_upper_reverse':sum(k in rev for k in ups),'fresh_unaffected_prerequisites':sum(k not in rev for k in ups),'source_changed_upper':[k for k in ups if a[k]['source']!=before[k]['source']]}
(D/'causal.json').write_text(json.dumps(answer,indent=2)+'\n');print(json.dumps(answer,indent=2))
