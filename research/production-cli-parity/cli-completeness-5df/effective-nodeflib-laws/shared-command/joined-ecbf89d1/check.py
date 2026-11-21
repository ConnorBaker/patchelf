"""Audit source, transitive compiler membership and evidence of prior controls."""
from pathlib import Path
import functools,gzip,json,sys,subprocess,hashlib
here=Path(__file__).resolve().parent;r=Path(sys.argv[1]).resolve();native=Path(sys.argv[2])
get=lambda p:json.loads(gzip.decompress(p));sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda rev,path:subprocess.check_output(['git','-C',r,'show',rev+':'+path])
n=get(native.read_bytes());product='ecbf89d1ce11f91affeb7249590cf8fada1bda22';assert n['revision']==product
q='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-c92c8d14/'
graphs={};stats={}
def norm(g):
 for v in g.values():
  if 'artifact' in v:v['facets']['.olean']=v.pop('artifact')
 return g
for side in ['public','cache']:
 p=here/side;g=norm(get((p/'bindings.json.gz').read_bytes()));old=norm(get(git('443aaa3c',q+('cache/' if side=='cache' else '')+'bindings.json.gz')));assert g.keys()==old.keys()
 physical=sum(v['physical'] for v in g.values());nonblank=sum(v['nonblank']for v in g.values());edges=sum(len(v['direct'])for v in g.values());members=n['roots'].keys()&g.keys()
 adapters=json.loads((p/'adapters.json').read_text());assert set(adapters)=={k for k in g.keys()-members if g[k]['source']!=old[k]['source']}
 assert all(g[k]['source']==v for k,v in adapters.items())
 @functools.lru_cache(None)
 def closure(k):
  return {k}.union(*(closure(a)for a in g[k]['direct']))
 for k,v in g.items():
  assert all(g[dep]['facets']['.olean']==h for dep,h in v['direct'].items()) and v['direct'].keys()==old[k]['direct'].keys()
  if k in members:
   assert set(n['setups'][k]['imports'])==closure(k)-{k}
   if k.startswith('Patchelf'):
    f='lean/'+k.replace('.','/')+'.lean';assert sha(git(product,f))==v['source']==n['sources'][f]
   else:assert v['source']==old[k]['source'] and n['cli']=='7802da01beb530bf051ab657443f9cd9bc3e1a29'
 graphs[side]=g
 stats[side]=dict(modules=len(g),physical=physical,nonblank=nonblank,edges=edges,normal=len(members),nativeIdenticalInterface=sum(n['roots'][k]==g[k]['facets']['.olean']for k in members),totalHashes=sum(1+len(v['facets'])for v in g.values()),adapters=sorted(adapters))
a,b=graphs.values();same={k for k in a.keys()&b.keys() if a[k]==b[k]};diff=sorted((a.keys()&b.keys())-same);assert diff==['ModeChain','ModeVirtualFrame'];assert all(set(a[k]['direct'])<=same for k in same)
stats['shared']=len(same);stats['incompatible']=diff;stats['native']=n['native'];stats['nativeBindings']=sha(native.read_bytes())
print(json.dumps(stats,indent=2))
