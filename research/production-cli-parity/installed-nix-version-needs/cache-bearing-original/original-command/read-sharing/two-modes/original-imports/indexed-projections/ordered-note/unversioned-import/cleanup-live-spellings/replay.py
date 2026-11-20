"""Recompile the optional proof client from pinned sources against the selected public library."""
import argparse, pathlib, subprocess, os, hashlib, gzip, json, tempfile
P=pathlib.Path; here=P(__file__).resolve().parent
parser=argparse.ArgumentParser()
for k in ['repo','sdk']:parser.add_argument('--'+k,type=P,required=True)
parser.add_argument('--lib',type=P,action='append',required=True)
a=parser.parse_args()
g=json.load(gzip.open(here/'graph.json.gz'))
own=['LiveReads','ReadTail','LiveFixed','LivePlan','LiveGate','Cases','Mutant']
def digest(d):return hashlib.sha256(d).hexdigest()
def find(p):return next(r/p for r in a.lib if (r/p).is_file())
def git(*args):return subprocess.check_output(['git','-C',a.repo,*args])
for n,r in g.items():
 for k,h in r['direct'].items():assert g[k]['olean']==h,(n,k)
 local=here/'source'/(n+'.lean')
 patch=here/'parents'/(n+'.lean')
 d=local.read_bytes() if n in own else patch.read_bytes() if patch.is_file() else git('cat-file','blob',r['blob'])
 assert digest(d)==r['source'],n
 if n not in own:
  f=find(P(*n.split('.')).with_suffix('.olean'));assert digest(f.read_bytes())==r['olean'],n
with tempfile.TemporaryDirectory() as wd:
 w=P(wd);env=os.environ|{'PATH':str(a.sdk.resolve())+':'+os.environ['PATH'],'LEAN_PATH':':'.join(map(str,[w,*[p.resolve() for p in a.lib]]))}
 path='research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command/read-sharing/two-modes/original-imports/indexed-projections/ordered-note/unversioned-import/cross-origin/cached-consumer.so.gz'
 fixture=w/'cached-consumer.so'
 fixture.write_bytes(gzip.decompress(git('show','3c3f3dab0dfec745683b81e30f487775db956c8b:'+path)))
 assert digest(fixture.read_bytes())=='427920e1e8715921838218634e6cc5ad72d67b2af5e9e6962211f3b3c21b29a7'
 for n in own:
  src=w/(n+'.lean');src.write_bytes((here/'source'/src.name).read_bytes())
  ds=subprocess.check_output(['lean','--deps',src.name],cwd=w,env=env,text=True).splitlines()
  resolved={}
  for d in map(P,ds):
   for prefix in [w,*[p.resolve() for p in a.lib]]:
    if d.is_relative_to(prefix):
     resolved['.'.join(d.relative_to(prefix).with_suffix('').parts)]=digest(d.read_bytes());break
  assert resolved==g[n]['direct'],n
  if n in ['Cases','Mutant']:
   actual=subprocess.check_output(['lean','--run',src.name,str(fixture)],cwd=w,env=env)
   assert actual==(here/(n.lower()+'.log')).read_bytes(),n
  else:
   subprocess.run(['lean','-DwarningAsError=true','-o',n+'.olean',src.name],check=True,cwd=w,env=env)
   assert digest((w/(n+'.olean')).read_bytes())==g[n]['olean'],n
 subprocess.run(['leanchecker','LiveGate'],cwd=w,env=env,check=True)
print('five identical proof artifacts, kernel, six original actions and two altered-schedule controls passed')
