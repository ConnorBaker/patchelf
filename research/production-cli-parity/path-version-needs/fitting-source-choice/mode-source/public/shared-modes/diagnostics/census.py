from pathlib import Path
from functools import cache
import os,json,gzip,hashlib,subprocess,concurrent.futures
D=Path(__file__).parent;P=Path('/tmp/patchelf-f676-generalized-product-uwcr7cy3/repo/lean');S=Path('/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64');C=json.loads(gzip.decompress((D/'parent.json.gz').read_bytes()));env=os.environ.copy();env['LEAN_PATH']=str(D/'lib')
@cache
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def row(n):
 rel=Path(*n.split('.'));f=(D/'source'/rel).with_suffix('.lean');cat='research'
 if not f.exists():
  f=(P/rel).with_suffix('.lean');cat='product'
 if not f.exists():f=(P/'.lake/packages/Cli'/rel).with_suffix('.lean');cat='Cli'
 assert f.exists(),(n,f)
 direct={};sdk={}
 for line in subprocess.check_output([S/'bin/lean','--deps',f],env=env,text=True).splitlines():
  q=Path(line)
  if q.is_relative_to(S):sdk[str(q.relative_to(S))]=H(q);continue
  dep='.'.join(q.relative_to(D/'lib').with_suffix('').parts);root=q.with_suffix('');direct[dep]={ext:H(Path(str(root)+ext)) for ext in ['.olean','.olean.private','.olean.server','.ir'] if Path(str(root)+ext).exists()}
 root=D/'lib'/rel;facets={ext:H(Path(str(root)+ext)) for ext in ['.olean','.olean.private','.olean.server','.ir'] if Path(str(root)+ext).exists()};assert '.olean'in facets,n
 b=f.read_bytes();r={'category':cat,'sourceSha':H(f),'facets':facets,'physical':len(b.splitlines()),'nonblank':sum(bool(x.strip()) for x in b.splitlines()),'direct':direct,'sdk':sdk}
 if n in C:
  r['compactParentSourceEqual']=r['sourceSha']==C[n]['sourceSha'];r['compactParentArtifactEqual']=r['facets']==C[n]['facets'];r['compactParentBindingsEqual']=r['direct']==C[n]['direct']
 return n,r
A={};todo={'ModePublication','RawMode','PublishedCases'}
while todo:
 with concurrent.futures.ThreadPoolExecutor(6) as ex:batch=dict(ex.map(row,sorted(todo)))
 A.update(batch);todo={x for r in batch.values() for x in r['direct'] if x not in A}
for n,r in A.items():
 for x,facets in r['direct'].items():assert facets==A[x]['facets'],(n,x)
def cone(n):
 seen=set()
 def go(x):
  if x not in seen:
   seen.add(x)
   for d in A[x]['direct']:go(d)
 go(n);return seen
cost={}
for n in ['ModePublication','RawMode','PublishedCases']:
 ns=cone(n);cost[n]={cat:[len(xs),sum(A[x]['physical'] for x in xs),sum(A[x]['nonblank'] for x in xs)] for cat in ['all','research','product','Cli'] for xs in [[x for x in ns if cat=='all' or A[x]['category']==cat]]}
(D/'sources.json.gz').write_bytes(gzip.compress(json.dumps(A,sort_keys=True,separators=(',',':')).encode(),mtime=0));(D/'cost.json').write_text(json.dumps({'roots':cost,'nodes':len(A),'directEdges':sum(len(r['direct']) for r in A.values()),'sdkEdges':sum(len(r['sdk']) for r in A.values()),'compactEqualResearch':[n for n,r in A.items() if r['category']=='research' and r.get('compactParentBindingsEqual') and r.get('compactParentArtifactEqual') and r.get('compactParentSourceEqual')],'freshResearch':[n for n,r in A.items() if r['category']=='research' and not (r.get('compactParentBindingsEqual') and r.get('compactParentArtifactEqual') and r.get('compactParentSourceEqual'))]},indent=2));print(json.dumps(cost,indent=2),flush=True)
