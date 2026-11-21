from pathlib import Path
import os,gzip,json,hashlib,subprocess as sp,concurrent.futures as cf,collections
D=Path(__file__).parent;L=D/'lower';S=Path(os.environ['PROOF_SDK']);low=json.load(gzip.open(D/'lower.json.gz'));sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();cost={};allrows={}
for n in ['public','cache','retry']:
 Q=D/n;W=Q/'joined';old=json.load(gzip.open(Q/'bindings.json.gz'));comparison=json.load(gzip.open(Q/'previous.json.gz'));env=dict(os.environ,LEAN_PATH=str(W)+':'+str(L),PATH=str(S)+':'+os.environ['PATH'])
 def read(k):
  f=Path(k.replace('.','/')+'.lean');r=low[k] if k in low else old[k];assert sha(W/f)==r['source'],(n,k,'source');dd={}
  for x in sp.check_output([S/'lean','--deps',f],cwd=W,env=env,text=True).splitlines():
   p=Path(x)
   if p.is_relative_to(W):dd[str(p.relative_to(W).with_suffix('')).replace('/','.')]=sha(p)
   elif p.is_relative_to(L):dd[str(p.relative_to(L).with_suffix('')).replace('/','.')]=sha(p)
  assert set(dd)==set(r.get('deps',r.get('direct'))),(n,k,'edges')
  facets={e:sha((W/f).with_suffix(e)) for e in ['.olean','.ir','.olean.private','.olean.server'] if (W/f).with_suffix(e).exists()}
  if k in low:
   assert dd==low[k]['deps'],(n,k,'lower bindings')
   for e,h in low[k]['facets'].items():assert sha((W/f).with_suffix(e))==h,(n,k,e)
  else:
   done=json.load(open(Q/'logs'/(k+'.done')));assert done=={'source':sha(W/f),'deps':dd,'facets':facets},(n,k,'strict binding')
  ls=(W/f).read_text().splitlines();return k,dict(source=sha(W/f),artifact=facets['.olean'],deps=dd,facets=facets,physical=len(ls),nonblank=sum(bool(x.strip()) for x in ls))
 with cf.ThreadPoolExecutor(max_workers=4) as pool:rows=dict(pool.map(read,old))
 assert all(rows[k]['artifact']==h for r in rows.values() for k,h in r['deps'].items())
 (Q/'final.json.gz').write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0));allrows[n]=rows;cost[n]=dict(modules=len(rows),physical=sum(r['physical'] for r in rows.values()),nonblank=sum(r['nonblank'] for r in rows.values()),edges=sum(len(r['deps']) for r in rows.values()),source_changes=[k for k in rows if k not in low and rows[k]['source']!=comparison[k]['source']]);print(n,cost[n],flush=True)
 roots={'public':['ThreeCommands','PackageCommands','GroupMain','PublicFile','Standalone','PublicFamily','WidthPublication','CrossedCommand','CrossedSource'],'cache':['OrdinaryCacheSource','EraseAfterSource','Primary'],'retry':['OriginalCommand']}[n]
 p=sp.run([S/'leanchecker',*roots],cwd=W,env=env,stdout=sp.PIPE,stderr=sp.STDOUT);(Q/'kernel.log').write_bytes(p.stdout);assert p.returncode==0,(n,p.stdout[-1000:]);print(n,'kernels PASS',flush=True)
(D/'cost.json').write_text(json.dumps(cost,indent=2)+'\n')
# Same direct artifacts alone are insufficient: check full source/dependency ancestry for every shared upper interface.
def sig(rows,k,memo):
 if k not in memo:memo[k]=hashlib.sha256(json.dumps([rows[k]['source'],sorted(rows[k]['facets'].items()),[(q,sig(rows,q,memo)) for q in sorted(rows[k]['deps'])]]).encode()).hexdigest()
 return memo[k]
buckets=collections.defaultdict(list)
for n,rows in allrows.items():
 memo={}
 for k,r in rows.items():
  if k not in low:buckets[(k,r['source'],r['artifact'],tuple(sorted(r['deps'].items())))].append((n,sig(rows,k,memo)))
assert all(len({s for n,s in v})==1 for v in buckets.values()),'ambiguous artifact-only ancestry reuse';print('PASS all cross-family shared interfaces complete source/facet/import ancestry')
