from pathlib import Path
import gzip,json,hashlib
D=Path(__file__).parent;H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();G=json.loads(gzip.decompress((D/'sources.json.gz').read_bytes()));P=json.loads(gzip.decompress((D/'parent.json.gz').read_bytes()));affected=set(json.loads((D/'affected.json').read_text()));fresh=retained=bindings=0
for n,r in G.items():
 for x,f in r['direct'].items():assert f==G[x]['facets'],(n,x)
 if n in affected:
  expected={}
  for path,facets in json.loads((D/'logs'/(n+'.bindings.json')).read_text()).items():
   q=Path(path)
   for ext,h in facets.items():assert H(Path(str(q.with_suffix(''))+ext))==h,(n,path,ext)
   if q.is_relative_to(D/'lib'):
    dep='.'.join(q.relative_to(D/'lib').with_suffix('').parts);assert facets==G[dep]['facets'],(n,dep);expected[dep]=facets
   bindings+=len(facets)
  assert expected==r['direct'],n
  fresh+=1
 elif n=='Patchelf.CLI.Flags':
  a=json.loads((D/'product-authority.json').read_text());assert r['sourceSha']==a['sourceSha']and r['facets']==a['flagsFacets']and r['direct']==P[n]['direct']and r['sdk']==P[n]['sdk'];retained+=1
 else:
  assert r['sourceSha']==P[n]['sourceSha']and r['facets']==P[n]['facets']and r['direct']==P[n]['direct']and r['sdk']==P[n]['sdk'],n
  retained+=1
print(json.dumps({'nodes':len(G),'fresh':fresh,'unchangedInherited':retained-1,'changedProductFromVerifiedAuthority':1,'projectEdges':sum(len(r['direct'])for r in G.values()),'sdkEdges':sum(len(r['sdk'])for r in G.values()),'freshFacetBindings':bindings},indent=2))
