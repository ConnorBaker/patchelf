#!/usr/bin/env python3
import gzip,json,pathlib
q=pathlib.Path(__file__).resolve().parent;g=json.load(gzip.open(q/'cost-graph.json.gz'))
def count(root):
 seen=set()
 def walk(n):
  if n in seen:return
  seen.add(n)
  for k in g[n]['direct']:walk(k)
 walk(root)
 return {'modules':len(seen),'physical':sum(g[n]['physical']for n in seen),'nonblank':sum(g[n]['nonblank']for n in seen)}
r=json.loads((q/'cost.json').read_text())
assert count('ObjectCases')==r['old'];assert count('BackedCases')==r['new'];print(r)
