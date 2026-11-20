import concurrent.futures as cf,gzip,hashlib,json,os,subprocess as sp,sys
from pathlib import Path
D=Path(__file__).parent; R=Path(sys.argv[1]).resolve(); mode=sys.argv[2]
p=R/'research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command';m=json.load(gzip.open(p/'read-sharing/two-modes/original-imports/ledger.json.gz')); baseline=json.load(gzip.open(p/'closure.json.gz'));routes=json.load(gzip.open(p/'source-routes.json.gz'))
changed={'ErasedVersionSections','CrossVersionSections','LinkedVersionSpans','FinalVersions'}
sdk=Path(os.environ['PROJECTION_LEAN_SDK'])
env=dict(os.environ,LEAN_PATH=str(D/'lib'),PATH=str(sdk/'bin')+':'+os.environ['PATH'])
def path(n):return Path(*n.split('.'))
def sha(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
from functools import cache
@cache
def affected(n):return n in changed or any(affected(k) for k in m[n]['direct'])
expected={n for n in m if mode=='all' or not affected(n)}
def build(n):
 p=path(n).with_suffix('.lean');o=D/'lib'/p.with_suffix('.olean');o.parent.mkdir(exist_ok=True,parents=True);flags=[]
 if '.olean.private' in baseline.get(n,{}).get('facets',{}) and (routes[n][1].startswith('lean/') or routes[n][0]=='external-Cli-package'):
  setup=D/'log'/(n+'.setup.json');setup.write_text(json.dumps(dict(name=n,package='Cli' if routes[n][0]=='external-Cli-package' else 'patchelf',isModule=True,importArts={},plugins=[],dynlibs=[],options={})))
  flags=['--setup',str(setup)]
 with open(D/'log'/(n+'.log'),'w') as log:sp.run([sdk/'bin/lean',*flags,'-DwarningAsError=true','-o',o,p],env=env,cwd=D/'src',stdout=log,stderr=sp.STDOUT,check=True)
 if not affected(n):assert sha(o)==m[n]['olean'],n
done={n for n in expected if (D/'lib'/path(n).with_suffix('.olean')).is_file()}
for n in done:
 if not affected(n):assert sha(D/'lib'/path(n).with_suffix('.olean'))==m[n]['olean'],n
waiting=expected-done;active={}
with cf.ThreadPoolExecutor(max_workers=5) as ex:
 while waiting or active:
  for n in sorted(waiting):
   if len(active)<5 and set(m[n]['direct'])<=done:
    waiting.remove(n);active[ex.submit(build,n)]=n
  if not active:raise ValueError(waiting)
  for j in cf.wait(active,return_when=cf.FIRST_COMPLETED).done:
   n=active.pop(j);j.result();done.add(n);print(n,flush=True)
print('COMPLETE',len(done))
