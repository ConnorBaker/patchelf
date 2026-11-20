"""Replay from the recorded original 370-module source/library and pinned Lean SDK."""
import argparse, gzip, hashlib, json, os, subprocess as sp
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
for key in ('source','lib','sdk','work'):parser.add_argument('--'+key,type=Path,required=True)
parser.add_argument('--role',action='append',default=[],type=Path)
parser.add_argument('--cached-consumer',type=Path)
a=parser.parse_args()
here=Path(__file__).resolve().parent
base=a.lib.resolve(); sdk=a.sdk.resolve();out=a.work.resolve();out.mkdir(exist_ok=True,parents=True)
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def graph(k):return json.loads(gzip.decompress((here/(k+'-graph.json.gz')).read_bytes()))
old,new=graph('old'),graph('selected')
def rel(n):return Path(*n.split('.'))
def inputs(n):
 f=rel(n).with_suffix('.lean')
 return a.source/f,base/rel(n).with_suffix('.olean')
for n,r in old.items():
 s,o=inputs(n)
 assert digest(s)==r['source'] and digest(o)==r['olean'],n
selected=out/'selected';study=out/'study'
for p in [selected,study]:p.mkdir(exist_ok=True)
def lean(call,roots,folder):
 env=dict(os.environ,PATH=str(sdk/'bin')+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,roots)))
 return sp.run(call,cwd=folder,env=env,check=True,stdout=sp.PIPE,stderr=sp.STDOUT,text=True).stdout
def compile(s,o,roots):
 return lean(['lean','-j1','-DwarningAsError=true','-o',o,s.name],roots,s.parent)
def run(f,roots,*args):
 return lean(['lean','-DwarningAsError=true','--run',here/f,*args],roots,out)
affected={'VersionFrames'}
while any(n not in affected and set(r['direct'])&affected for n,r in old.items()):
 affected.update(n for n,r in old.items() if set(r['direct'])&affected)
done=set()
while done!=affected:
 ready=sorted(n for n in affected-done if not ((set(old[n]['direct'])&affected)-done));assert ready
 for n in ready:
  s=here/'VersionFrames.lean' if n=='VersionFrames' else inputs(n)[0].resolve()
  o=selected/rel(n).with_suffix('.olean')
  o.parent.mkdir(parents=True,exist_ok=True)
  compile(s,o,[selected,base]);assert digest(o)==new[n]['olean'],n
 done.update(ready)
for n in ['VersionStepCorrection','VersionStepLaw','StepLoopLaw']:
 compile(here/(n+'.lean'),study/(n+'.olean'),[study,base])
lean(['leanchecker','StepLoopLaw'],[study,base],out)
for n in ['VersionStepCorrection','Coherence']:
 compile(here/(n+'.lean'),selected/(n+'.olean'),[selected,base])
lean(['leanchecker','Coherence'],[selected,base],out)
lean(['leanchecker','CacheModeQualified'],[selected,base],out)
if a.role:print(run('RoleCases.lean',[study,base],*[p.resolve() for p in a.role]),end='')
if a.cached_consumer:
 for m,roots in [('old',[base]),('new',[selected,base])]:
  result=run('CommandCases.lean',roots,a.cached_consumer.resolve(),'.')
  assert result==(here/'logs'/(m+'-command.log')).read_text(),(m,result)
  print(m,result)
print('PASS',len(old),'modules;',len(affected),'selected reverse')
