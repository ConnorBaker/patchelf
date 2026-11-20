"""Rebuild the fitting source candidate using the verified 340-module donor."""
from pathlib import Path
import argparse,concurrent.futures as cf,hashlib,json,gzip,os,subprocess as sp
ap=argparse.ArgumentParser()
for k in ('repo','donor','sdk','out'):ap.add_argument('--'+k,type=Path,required=True)
ap.add_argument('--extra-old',type=Path)
a=ap.parse_args(); repo=a.repo.resolve();out=a.out.resolve();w=a.donor.resolve();sdk=a.sdk.resolve()
out.mkdir(parents=True,exist_ok=True)
here=Path(__file__).parent.resolve()
base='research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command/read-sharing/two-modes/original-imports/indexed-projections/ordered-note/'
def archived(oid,k):return sp.check_output(['git','-C',repo,'show',oid+':'+base+k])
def loadcut(n):return archived('9594217f70750e263511e569b3220e75307328ac','production-bind/'+n)
def loadopt(n):return archived('ec5f3e16273d40859a5c7f9c23a1768a309c3b4a','unversioned-import/optional-step/'+n)
pin=json.loads(gzip.decompress(loadcut('selected.json.gz')));opt=json.loads(gzip.decompress(loadopt('selected-graph.json.gz')))
def rel(n,e):return Path(*n.split('.')).with_suffix(e)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def compile(n,s,b,roots):
 env=dict(os.environ,PATH=str(sdk/'bin')+':'+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,roots)))
 result=sp.run(['lean','-j1','-DwarningAsError=true','-R',s.parent,'-o',b/rel(n,'.olean'),s],env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
 (out/(b.name+'-'+n+'.log')).write_text(result.stdout)
 if result.returncode:raise ValueError(n,result.stdout[:900])
def resolve(roots,n):
 return next((r/rel(n,'.olean')for r in roots if (r/rel(n,'.olean')).exists()),None)
def material(group,roots,graph,dirty,changes):
 b=roots[0];b.mkdir(exist_ok=True)
 fresh=[];reused=[];pending=set(graph)
 while pending:
  now=sorted(n for n in pending if not set(graph[n]['direct'])&pending)
  assert now
  def build(n):
   p=rel(n,'.lean');r=graph[n];s=w/'src'/p
   if n in changes:
    s=out/'source'/p;s.parent.mkdir(parents=True,exist_ok=True);s.write_bytes(changes[n])
   assert sha(s)==r['source'],n
   for k,v in r['direct'].items():assert sha(resolve(roots,k))==v,(n,k)
   x=resolve(roots,n)
   if n in dirty or x is None or sha(x)!=r['olean']:
    assert '.' not in n,(n,'production dependency cannot be rebuilt here')
    compile(n,s,b,roots);x=resolve(roots,n);fresh.append(n)
   else:reused.append(n)
   assert sha(x)==r['olean'],(group,n)
  with cf.ThreadPoolExecutor(3) as ex:list(ex.map(build,now))
  pending.difference_update(now)
 print(group,'fresh',len(fresh),'reused',len(reused),flush=True)
 (out/(group+'-build.json')).write_text(json.dumps(dict(fresh=sorted(fresh),reused=sorted(reused)),indent=2))
oldroots=[out/'old']+([a.extra_old.resolve()] if a.extra_old else [])+[w/'lib'];old=pin['old']
material('old',oldroots,old,set(),{})
g=pin['new']
for r in g.values():
 if 'VersionFrames' in r['direct']:r['direct']['VersionFrames']=opt['VersionFrames']['olean']
g['VersionFrames'].update({k:opt['VersionFrames'][k] for k in ['source','olean']})
changed={'VersionFrames':loadopt('VersionFrames.lean')}
for n in ['CacheModeSinglePass','CacheModeGuards','CacheModeCommand']:changed[n]=loadcut('src/'+n+'.lean')
dirty=set(changed)
while 1:
 l=len(dirty);dirty.update(n for n,r in g.items() if set(r['direct'])&dirty)
 if len(dirty)==l:break
roots=[out/'joint',*oldroots]
material('joint',roots,g,dirty,changed)
(out/'union-reverse.json').write_text(json.dumps(sorted(dirty),indent=2))
(out/'joined.json.gz').write_bytes(gzip.compress(json.dumps(g,sort_keys=True,separators=(',',':')).encode(),mtime=0))
env=dict(os.environ,PATH=str(sdk/'bin')+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,roots)))
for n in ['CacheModeUseful','CacheModeWitness']:sp.run(['leanchecker',n],cwd=out/'joint',env=env,check=True)
print('PASS kernels for public theorem and witness',flush=True)
