from pathlib import Path
import gzip,json,hashlib,subprocess as sp,os,concurrent.futures as cf,collections,functools
D=Path(__file__).parent;L=D/'lower';S=Path(os.environ['PROOF_SDK']);P=Path(os.environ['PARITY_REPO'])/'research/production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command/joined-912e9c71f';low=json.load(gzip.open(D/'lower.json.gz'));sha=functools.lru_cache(None)(lambda p:hashlib.sha256(p.read_bytes()).hexdigest())
roots={'public':['ThreeCommands','PackageCommands','GroupMain','PublicFile','Standalone','PublicFamily','WidthPublication','CrossedCommand','CrossedSource','CacheDefault'],'cache':['OrdinaryCacheSource','EraseAfterSource','Primary'],'retry':['OriginalCommand'],'provider':['Closure','ChangedProvider','StandaloneProvider','Shared','OriginalDSO']}
allrows={};cost={}
for n in ['cache','retry','public','provider']:
 W=D/n/('work' if n=='provider' else 'joined');env=os.environ|{'LEAN_PATH':str(W),'PATH':str(S)+':'+os.environ['PATH']};old=json.load(gzip.open(P/n/'bindings.json.gz'));fresh=json.load(gzip.open(D/(n+'-fresh.json.gz')))
 for k in roots[n]:
  assert (W/Path(*k.split('.')).with_suffix('.olean')).exists(),(n,k,'not built')
 def read(k):
  f=Path(*k.split('.')).with_suffix('.lean');r=low[k] if k in low else fresh.get(k);dd={};sdk={}
  for x in sp.check_output([S/'lean','--deps',f],cwd=W,env=env,text=True).splitlines():
   p=Path(x)
   if p.is_relative_to(W):dd[str(p.relative_to(W).with_suffix('')).replace('/','.')]=sha(p)
   elif p.is_relative_to(L):dd[str(p.relative_to(L).with_suffix('')).replace('/','.')]=sha(p)
   else:sdk[str(p)]=sha(p)
  facets={e:sha((W/f).with_suffix(e)) for e in ['.olean','.ir','.olean.private','.olean.server'] if (W/f).with_suffix(e).exists()}
  if r:
   assert sha(W/f)==r['source'] and dd==r['direct'] and facets==r['facets'],(n,k,'binding mismatch')
  lines=(W/f).read_text().splitlines();return k,{'source':sha(W/f),'facets':facets,'direct':dd,'sdk':sdk,'physical':len(lines),'nonblank':sum(bool(x.strip()) for x in lines)}
 names=list(old)+[k for k in roots[n] if k not in old]
 with cf.ThreadPoolExecutor(max_workers=3) as pool:rows=dict(pool.map(read,names))
 assert all(rows[k]['facets']['.olean']==v for r in rows.values() for k,v in r['direct'].items()),(n,'closure')
 (D/n/'final.json.gz').write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0));allrows[n]=rows
 cost[n]={'modules':len(rows),'physical':sum(r['physical'] for r in rows.values()),'nonblank':sum(r['nonblank'] for r in rows.values()),'edges':sum(len(r['direct']) for r in rows.values()),'sdk_bindings':sum(len(r['sdk']) for r in rows.values()),'extra_roots_outside_prior_ledger':[k for k in roots[n] if k not in old],'research_source_changes':[k for k in old if k not in low and rows[k]['source']!=old[k]['source']]}
 print(n,cost[n],flush=True)
 with (D/n/'kernel-all.log').open('w') as out:p=sp.run([S/'leanchecker',*roots[n]],cwd=W,env=env,stdout=out,stderr=sp.STDOUT)
 assert p.returncode==0,n;print(n,'KERNEL PASS',flush=True)
# The identity includes complete recursive compiler source/facet/import ancestry.
union={}
for n,rows in allrows.items():
 memo={}
 def sig(k):
  if k not in memo:
   r=rows[k];memo[k]=hashlib.sha256(json.dumps([k,r['source'],r['facets'],[(x,sig(x)) for x in sorted(r['direct'])]],sort_keys=True).encode()).hexdigest()
  return memo[k]
 for k,r in rows.items():union[sig(k)]=r
cost['union']={'ancestry_nodes':len(union),'physical':sum(r['physical'] for r in union.values()),'nonblank':sum(r['nonblank'] for r in union.values()),'edges':sum(len(r['direct']) for r in union.values())}
(D/'cost.json').write_text(json.dumps(cost,indent=2)+'\n');print('ALL FOUR AUDITED',cost['union'],flush=True)
