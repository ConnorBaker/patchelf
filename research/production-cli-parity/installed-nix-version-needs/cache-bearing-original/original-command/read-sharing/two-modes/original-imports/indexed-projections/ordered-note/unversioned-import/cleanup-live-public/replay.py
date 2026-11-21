"""Build and run the original-source admission proof against the recorded public parent."""
import argparse,hashlib,gzip,json,subprocess,tempfile,os,pathlib,concurrent.futures
P=pathlib.Path;here=P(__file__).resolve().parent
a=argparse.ArgumentParser()
for k in ['repo','sdk']:a.add_argument('--'+k,type=P,required=True)
a.add_argument('--lib',type=P,action='append',required=True)
a=a.parse_args()
g=json.load(gzip.open(here/'graph.json.gz')); native=json.loads((here/'native.json').read_text())
own='LiveReads ReadTail LiveFixed LivePlan LiveGate LiveBuild LiveBuildRead CrossCompatible SourcePairWitness OriginalRoles OriginalAdmission NoVersym NoVersionRoles PolicyAbsent EmptyReadings AbsentSections AbsentPair OriginalGates PlainSourceCheck PlainAdmission LivePublication PublicCases'.split()
def git(*args):return subprocess.check_output(['git','-C',a.repo,*args])
def h(d):return hashlib.sha256(d).hexdigest()
prefix='research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command/read-sharing/two-modes/original-imports/indexed-projections/ordered-note/unversioned-import'
assert all(g[k]['olean']==sha for r in g.values() for k,sha in r['direct'].items())
with tempfile.TemporaryDirectory() as temp:
 w=P(temp);libs=[w,*[p.resolve()for p in a.lib]]
 env=os.environ|{'PATH':str(a.sdk.resolve())+':'+os.environ['PATH'],'LEAN_PATH':':'.join(map(str,libs))}
 for k,r in g.items():
  n=k+'.lean';s=here/'source'/n;p=here/'parents'/n
  d=s.read_bytes() if s.exists() else p.read_bytes() if p.exists() else git('cat-file','blob',r['blob'])
  assert h(d)==r['source'],k
  relative=P(*k.split('.')).with_suffix('.lean')
  source=w/relative if k in own else w/'audit-sources'/relative
  source.parent.mkdir(parents=True,exist_ok=True)
  source.write_bytes(d)
  if k not in own:
   rel=P(*k.split('.')).with_suffix('.olean')
   f=next(p/rel for p in libs if (p/rel).is_file());assert h(f.read_bytes())==r['olean'],k
 def run(args,**kw):return subprocess.run(args,cwd=w,env=env,check=True,**kw)
 for k in own:
  n=k+'.lean';ds=run(['lean','--deps',n],capture_output=True,text=True).stdout.splitlines()
  actual={}
  for d in map(P,ds):
   for p in libs:
    if d.is_relative_to(p):actual['.'.join(d.relative_to(p).with_suffix('').parts)]=h(d.read_bytes());break
  assert actual==g[k]['direct'],k
  if k=='PublicCases':continue
  run(['lean','-DwarningAsError=true','-o',k+'.olean',n]);assert h((w/(k+'.olean')).read_bytes())==g[k]['olean'],k
 # Resolve all inherited project imports with the actual compiler and ordered library path.
 def audit(item):
  name, row = item
  source = (w if name in own else w/'audit-sources') / P(*name.split('.')).with_suffix('.lean')
  paths = run(['lean', '--deps', str(source)], capture_output=True, text=True).stdout.splitlines()
  direct = {}
  for filename in paths:
   path = P(os.path.abspath(filename))
   for root in libs:
    if path.is_relative_to(root):
     key = '.'.join(path.relative_to(root).with_suffix('').parts)
     direct[key] = h(path.read_bytes())
     break
  assert direct == row['direct'], (name, direct.keys() ^ row['direct'].keys())
  return len(direct)
 with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
  edges = sum(ex.map(audit, g.items()))
 print(f'{len(g)} project sources and {edges} compiler-selected imports verified', flush=True)
 run(['leanchecker','LivePublication'])
 src=w/'cached-consumer.so';src.write_bytes(gzip.decompress(git('show','3c3f3dab:'+prefix+'/cross-origin/cached-consumer.so.gz')))
 def case(m):
  q=run(['lean','--run','PublicCases.lean',str(src),str(w),m],capture_output=True)
  assert q.stdout==(here/('public-'+m+'.log')).read_bytes()
 with concurrent.futures.ThreadPoolExecutor(max_workers=2)as ex:list(ex.map(case,['plain','force']))
 assert h(src.read_bytes())==native['input']
 for r in native['rows']:assert h((w/(r['mode']+'-'+r['tag'])).read_bytes())==r['output']
print('21 exact fresh proof modules, actual public theorem kernel, six original-source admissions and six actual output hashes passed')
