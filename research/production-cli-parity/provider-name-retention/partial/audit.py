from pathlib import Path
import gzip,json,hashlib,sys,os,subprocess,concurrent.futures
def run(repo,base,layer,sdk,pin):
 prev=json.load(gzip.open(base));sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
 def one(n):
  old=prev[n];f=Path(n.replace('.','/')+'.lean');p=layer/f
  if n.startswith('Patchelf.'):assert p.read_bytes()==subprocess.check_output(['git','-C',repo,'show',pin+':lean/'+str(f)]),n
  else:assert sha(p)==old['source']
  deps={}
  for x in subprocess.check_output([sdk/'lean','--deps',f],cwd=layer,env={**os.environ,'LEAN_PATH':str(layer)},text=True).splitlines():
   q=Path(x)
   if q.is_relative_to(layer):deps['.'.join(q.relative_to(layer).with_suffix('').parts)]=sha(q)
  assert set(deps)==set(old['direct'])
  lines=p.read_text().splitlines()
  return n,dict(source=sha(p),artifact=sha(p.with_suffix('.olean')),direct=deps,physical=len(lines),nonblank=sum(bool(x.strip()) for x in lines),facets={ext:sha(p.with_suffix(ext))for ext in old['facets']})
 with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:r=dict(pool.map(one,prev))
 for n in r:
  for k,h in r[n]['direct'].items():assert h==r[k]['artifact'],(n,k)
 return r
if __name__=='__main__':
 k,d,sdk=map(Path,sys.argv[1:]);rs=run(k.parents[2],k/'selected-bindings.json.gz',d/'shared',sdk,(d/'pin').read_text().strip());(d/'verified.json.gz').write_bytes(gzip.compress(json.dumps(rs,sort_keys=True).encode(),mtime=0))
 print(len(rs),sum(r['physical']for r in rs.values()),sum(r['nonblank']for r in rs.values()),sum(len(r['direct'])for r in rs.values()))
