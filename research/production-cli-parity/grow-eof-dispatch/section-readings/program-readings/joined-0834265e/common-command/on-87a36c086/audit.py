import pathlib,os,json,gzip,hashlib,subprocess as sp,concurrent.futures as cf
A=pathlib.Path(__file__).parent;W=A/'joined';S=pathlib.Path(os.environ.get('PROOF_SDK','/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'));old=json.load(gzip.open(A/'old.gz'));deps=json.load(open(A/'deps.json'));env=dict(os.environ,LEAN_PATH=str(W),PATH=str(S)+':'+os.environ['PATH'])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(k,e):return pathlib.Path(k.replace('.','/')+e)
def read(k):
 f=W/rel(k,'.lean');dd={}
 for z in sp.check_output([S/'lean','--deps',rel(k,'.lean')],cwd=W,env=env,text=True).splitlines():
  p=pathlib.Path(z)
  if p.is_relative_to(W):dd[str(p.relative_to(W).with_suffix('')).replace('/','.')]=sha(p)
 assert set(dd)==set(deps[k]),k
 lines=f.read_text().splitlines();r={'source':sha(f),'artifact':sha(f.with_suffix('.olean')),'direct':dd,'physical':len(lines),'nonblank':sum(bool(x.strip()) for x in lines),'facets':{x:sha(f.with_suffix(x)) for x in ['.ir','.olean.private','.olean.server'] if f.with_suffix(x).exists()}}
 if not k.startswith(('Patchelf.','Cli.')):assert r['source']==old[k]['source'],k
 return k,r
with cf.ThreadPoolExecutor(max_workers=4) as p:rows=dict(p.map(read,deps))
assert all(rows[n]['artifact']==h for r in rows.values() for n,h in r['direct'].items())
(A/'package/bindings.json.gz').write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0))
def cone(j,k):
 seen=set()
 def walk(n):
  if n in seen:return
  seen.add(n)
  for d in j[n]['direct']:walk(d)
 walk(k);return seen
def cost(j,cs):return {'modules':len(cs),'physical':sum(j[k]['physical'] for k in cs),'nonblank':sum(j[k]['nonblank'] for k in cs),'edges':sum(len(j[k]['direct']) for k in cs)}
roots=['ThreeCommands','PackageCommands','GroupMain','PublicFile','Standalone','PublicFamily','WidthPublication','CrossedCommand','CrossedSource']
report={'old_union':cost(old,set(old)),'new_union':cost(rows,set(rows)),'roots':{k:{'old':cost(old,cone(old,k)),'new':cost(rows,cone(rows,k))} for k in roots},'changed_source':sorted(k for k in rows if k in old and rows[k]['source']!=old[k]['source']),'changed_artifact':sorted(k for k in rows if k in old and rows[k]['artifact']!=old[k]['artifact'])}
(A/'package/audit.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
for k,n in [('PublicWidthCases','width-expected.log'),('CrossedCases','cross-expected.log')]:
 assert (A/'logs'/(k+'.log')).read_bytes()==(A/'previous'/n).read_bytes(),k
r=sp.run([S/'leanchecker',*roots],cwd=W,env=env,text=True,capture_output=True);(A/'package/kernel.log').write_text(r.stdout+r.stderr);assert r.returncode==0
print('PASS',len(rows),'bindings',sum(len(r['direct']) for r in rows.values()),'edges;9 kernels')
