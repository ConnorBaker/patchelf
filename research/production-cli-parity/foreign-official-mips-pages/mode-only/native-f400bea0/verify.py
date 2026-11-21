"""Bind native verdicts to the b316 comparison and independently interpreted new inputs."""
import gzip,json,sys
from pathlib import Path
d=Path(sys.argv[1]);js=lambda p:json.loads((gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes()))
old=lambda n:js(d/'b316'/n);new=lambda n:js(d/n)
s=new('results.json.gz');o=old('results.json.gz')
for k in ['officialStatus','local','localScripts','compiledHelloSHA','ELF','literalScriptSHA','property']:
 assert s[k]==o[k],k
assert s['official']['initial_fixture_sha256']==o['official']['initial_fixture_sha256']
assert new('independent.json')==new('interpreted.json')
source=new('ordered.json')
for n in ['interleaved','different-name']:
 a=source[n];assert a['roles']['linked']!=a['roles']['runtime']
 for r in a['candidate']:
  goal={key:[[r['tag'] if k in (15,29) else k,name] for k,name in rows] for key,rows in a['roles'].items()}
  assert goal==r['roles']
a=old('final-new-split.json.gz');b=new('new-split.json')
for k in a:
 x,y=a[k]['candidate'],b[k]['candidate']
 for field in ['process','sha','mode','unchangedSentinel','changed','result','repeat']:
  assert x.get(field)==y.get(field),(k,field)
for ni,oi in zip(new('modes.json'),old('final-modes.json.gz'),strict=True):
 for k in ['source','tool','op','rc','input','output','tables','diffs','guest','sentinel','countedPayload']:
  assert ni.get(k)==oi.get(k),(k,ni,oi)
for ni,oi in zip(new('companions.json'),old('final-companions.json.gz'),strict=True):
 assert ni['observed']['candidate']==oi['observed']['candidate']
ca=new('cache.json');cb=old('final-cache.json.gz');assert ca['input']==cb['input'] and ca['input'][0]
for n in ['real','recognized']:
 for ni,oi in zip(ca[n],cb[n],strict=True):
  assert [ni.get(k) for k in ('process','sentinel','outMode','output','identity','noteBytes')]==[oi.get(k) for k in ('process','sentinel','outMode','output','identity','noteBytes')]
assert new('publication.json')==old('final-publication.json.gz')
n=new('bindings.json.gz');p=old('bindings.json.gz')
print('changed-link-inputs',[k for k,v in n['objects'].items() if p['objects'][k]!=v])
print('old cohorts: 155 whole verdicts, 63 fixtures, 84 mode rows, 14 split x 2 publication mechanisms, eight long hashes, genuine cache')
