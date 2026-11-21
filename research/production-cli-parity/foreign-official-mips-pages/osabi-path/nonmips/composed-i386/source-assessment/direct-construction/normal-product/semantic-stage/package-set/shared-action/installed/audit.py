import gzip,hashlib,json,os,subprocess,sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def audit(w,names,root='GroupedConstruction'):
 def one(n):
  stem=Path(*n.split('.'));s=(w/stem).with_suffix('.lean');o=(w/stem).with_suffix('.olean')
  assert s.exists() and o.exists(),n
  deps=subprocess.check_output(['lean','--deps',str(s)],env=dict(os.environ,LEAN_PATH=str(w)),text=True).splitlines()
  raw=[str(Path(k).relative_to(w).with_suffix('')).replace('/','.') for k in deps if Path(k).is_relative_to(w)]
  return n,{'source':sha(s),'artifact':sha(o),'facets':{e:sha(p) for e in ('.ir','.olean.server','.olean.private') if (p:=(w/stem).with_suffix(e)).exists()},
     'physical':len(s.read_bytes().splitlines()),'nonblank':sum(bool(l.strip()) for l in s.read_bytes().splitlines()),'imports':raw}
 with ThreadPoolExecutor(4) as pool:r=dict(pool.map(one,names))
 seen=set()
 def walk(n):
  if n in seen:return
  seen.add(n)
  for i in r[n]['imports']:walk(i)
 walk(root)
 return {n:r[n] for n in seen}
if __name__=='__main__':
 w=Path(sys.argv[1]).resolve();old=json.load(gzip.open(sys.argv[2]));r=audit(w,[*old,'RoleEquations'])
 out=Path(sys.argv[3]);out.write_bytes(gzip.compress(json.dumps(r,sort_keys=True).encode(),mtime=0))
 print(len(r),sum(x['physical'] for x in r.values()),sum(x['nonblank'] for x in r.values()),sum(len(set(x['imports'])) for x in r.values()),sum(len(x['imports']) for x in r.values()))
