import pathlib,json,gzip,hashlib,subprocess as sp,concurrent.futures as cf,os
R=pathlib.Path(__file__).parent;W=R/'combined';a=json.load(gzip.open(R/'combined-parent.json.gz'));selected=set(json.load(open(R/'combined-reverse.json')));S=pathlib.Path(os.environ['PROOF_SDK']);env=dict(os.environ,LEAN_PATH=str(W),PATH=str(S)+':'+os.environ['PATH']);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert json.load(open(R/'combined-build-result.json'))['failed']==[]
def read(k):
 f=W/pathlib.Path(k.replace('.','/')+'.lean');h=sha(f);deps={}
 assert h==(json.load(gzip.open(R/'combined-product.json.gz'))[k]['source'] if k=='Patchelf.Elf.GrowEOF' else a[k]['source']),k
 for x in sp.check_output([S/'lean','--deps',f.relative_to(W)],cwd=W,env=env,text=True).splitlines():
  p=pathlib.Path(x)
  if p.is_relative_to(W):deps[str(p.relative_to(W).with_suffix('')).replace('/','.')]=sha(p)
 assert set(deps)==set(a[k]['deps']),k
 if k not in selected:assert deps==a[k]['deps'] and sha(f.with_suffix('.olean'))==a[k]['artifact'],k
 else:assert json.loads((R/'combined-logs'/(k+'.done')).read_text())==[h,deps],k
 ls=f.read_text().splitlines();return k,{'source':h,'artifact':sha(f.with_suffix('.olean')),'deps':deps,'physical':len(ls),'nonblank':sum(bool(x.strip()) for x in ls),'facets':{ex:sha(f.with_suffix(ex)) for ex in ['.lean','.olean','.ir','.olean.private','.olean.server'] if f.with_suffix(ex).exists()}}
with cf.ThreadPoolExecutor(max_workers=4) as pool:rows=dict(pool.map(read,a))
assert all(rows[n]['artifact']==h for r in rows.values() for n,h in r['deps'].items())
(R/'combined-public.json.gz').write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0))
def cone(k):
 out=set()
 def go(n):
  if n in out:return
  out.add(n)
  for d in rows[n]['deps']:go(d)
 go(k);return out
for k in ['Patchelf.Main','OriginalCommand']:
 cs=cone(k);print(k,len(cs),sum(rows[n]['physical'] for n in cs),sum(rows[n]['nonblank'] for n in cs),sum(len(rows[n]['deps']) for n in cs))
print('IR changes vs14769',[k for k in rows if rows[k]['facets'].get('.ir')!=a[k]['facets'].get('.ir')])
p=sp.run([S/'leanchecker','Patchelf.Main','OriginalCommand'],cwd=W,env=env,text=True,capture_output=True);(R/'combined-logs/kernel.log').write_text(p.stdout+p.stderr);assert p.returncode==0
print('PASS223whole actualsources/interfaces/edges,2endpoint kernels')
