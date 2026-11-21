from pathlib import Path
import json,gzip,hashlib,collections
D=Path(__file__).parent;low=json.load(gzip.open(D/'lower.json.gz'));buckets={};names=collections.defaultdict(set);out={}
for n in ['public','cache','retry']:
 a=json.load(gzip.open(D/n/'final.json.gz'));b=json.load(gzip.open(D/n/'previous.json.gz'));memo={}
 def sig(k):
  if k not in memo:memo[k]=hashlib.sha256(json.dumps([k,a[k]['source'],[(q,sig(q)) for q in sorted(a[k]['deps'])]]).encode()).hexdigest()
  return memo[k]
 ups=[k for k in a if k not in low];out[n]={'upper_instances':len(ups),'changed_source':[k for k in ups if a[k]['source']!=b[k]['source']],'changed_primary':[k for k in ups if a[k]['artifact']!=b[k]['artifact']],'changed_IR':[k for k in ups if a[k]['facets'].get('.ir')!=b[k]['facets'].get('.ir')],'changed_facets':[k for k in ups if a[k]['facets']!={e:h for e,h in b[k]['facets'].items() if e!='.lean'}]}
 for k,r in a.items():buckets[(k,sig(k))]=r;names[k].add(r['source'])
union=dict(source_binding_identities=len(buckets),physical=sum(r['physical'] for r in buckets.values()),nonblank=sum(r['nonblank'] for r in buckets.values()),edges=sum(len(r['deps']) for r in buckets.values()),different_source_same_name={k:len(v) for k,v in names.items() if len(v)>1},upper_comparison=out)
(D/'union-cost.json').write_text(json.dumps(union,indent=2)+'\n');print(json.dumps(union,indent=2))
