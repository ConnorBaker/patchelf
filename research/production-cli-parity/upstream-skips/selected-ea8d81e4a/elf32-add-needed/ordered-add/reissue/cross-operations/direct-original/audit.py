from pathlib import Path
import subprocess as sp,os,hashlib,json,gzip,concurrent.futures as cf
D=Path(__file__).parent;roots=[D/'proof',D/'lower'];S=Path(os.environ['DIRECT_SDK']);env=dict(os.environ,LEAN_PATH=':'.join(map(str,roots)),PATH=str(S)+':'+os.environ['PATH']);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest(); seen={}
def node(n):
 for r in roots:
  p=r/Path(n.replace('.','/')+'.lean')
  if p.is_file():return p,r
 raise Exception(n)
def visit(n):
 if n in seen:return
 p,r=node(n); d={};lines=sp.check_output([S/'lean','--deps',str(p)],cwd=r,env=env,text=True).splitlines()
 for x in lines:
  f=Path(x)
  for rr in roots:
   if f.is_relative_to(rr):
    k=str(f.relative_to(rr).with_suffix('')).replace('/','.');d[k]=sha(f);break
 s=p.read_text();seen[n]=dict(source=sha(p),facets={x:sha(p.with_suffix(x))for x in['.olean','.olean.private','.olean.server','.ir']if p.with_suffix(x).is_file()},direct=d,physical=len(s.splitlines()),nonblank=sum(bool(x.strip())for x in s.splitlines()))
 for k in d:visit(k)
def closure(n):
 s=set()
 def go(k):
  if k in s:return
  s.add(k)
  for z in seen[k]['direct']:go(z)
 go(n);return sorted(s)
for n in ['Patchelf.Main','DirectPublication']:visit(n)
for label,root in [('main','Patchelf.Main'),('source','DirectPublication')]:
 ns=closure(root);out={n:seen[n]for n in ns}
 with gzip.open(D/(label+'.gz'),'wt')as f:json.dump(out,f,sort_keys=True)
 print(label,len(ns),sum(x['physical']for x in out.values()),sum(x['nonblank']for x in out.values()),sum(len(x['direct'])for x in out.values()),flush=True)
with gzip.open(D/'union.gz','wt')as f:json.dump(seen,f,sort_keys=True)
b=json.load(gzip.open(D/'base.gz','rt')); changed={n for n,x in b.items()if seen.get(n,{}).get('source')!=x['source']};rev=set(changed)
while True:
 z=rev|{n for n,x in b.items()if set(x['direct'])&rev}
 if z==rev:break
 rev=z
print('source changes',sorted(changed),'reverse',sorted(rev))
for n,x in b.items():
 if n not in rev:assert x==seen[n],n
json.dump(dict(changed=sorted(changed),reverse=sorted(rev),unchanged=len(b)-len(rev)),open(D/'ancestry.json','w'),indent=2)
