from pathlib import Path
import collections, hashlib,json, os, re, subprocess,sys
from functools import cache
W=Path(__file__).resolve().parent;B=Path('/tmp/patchelf-chooser-retained-data-evzw7vv1');Q=B/'repo/lean';P=W/'repo/lean';sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64'; br=json.loads((B/'bindings.json').read_text())
@cache
def H(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def C(p,*cmd):return subprocess.check_output(['git','-C',p,*cmd])
def D(x):return hashlib.sha256(json.dumps(x,sort_keys=True).encode()).hexdigest()
def proj(p):
 rev=C(p,'rev-parse','HEAD').decode().strip(); src={}
 for n in C(p,'ls-files','-z','--','*.lean','*.c','*.h','lean-toolchain','lake-manifest.json').decode().split('\0'):
  if n:
   assert C(p,'show',rev+':lean/'+n)==(p/n).read_bytes(),n;src[n]=H(p/n)
 return src
def load(p):return {a['name']:a for q in (p/'.lake/build/ir').rglob('*.setup.json') for a in [json.loads(q.read_text())]}
def fpath(p,n,e):return p/('.lake/build/ir' if e.startswith('.c')else '.lake/build/lib/lean')/(n.replace('.','/')+e)
def inputs(p,S,base=None,fresh=None):
 edges=[];facets=[];retired=collections.Counter();inherited=0
 if fresh is None:fresh=set()
 for n,s in sorted(S.items()):
  for e in ('.olean','.olean.server','.olean.private','.ir','.ilean','.c','.c.o.export','.c.o.noexport'):
   q=fpath(p,n,e)
   if q.is_file():facets.append((n,e,H(q)))
   if base and n not in fresh:assert q.exists()==fpath(Q,n,e).exists() and (not q.exists()or H(q)==H(fpath(Q,n,e))),(n,e)
  for dep,ps in s['importArts'].items():
   for path in ps:
    a=Path(path);rr=('.lake/packages/Cli/.lake/build/lib/lean'if dep.startswith('Cli.')else'.lake/build/lib/lean');q=p/rr/Path(*dep.split('.')[:-1])/a.name;sha=H(q)
    if n in fresh:assert a==q and H(a)==sha,(n,dep,a,q)
    if a.is_file():assert H(a)==sha,(n,dep,a)
    else:
     assert n not in fresh
     retired[str(a).split('/.lake/')[0]]+=1
    edges.append((n,dep,a.name,sha))
  if base and n not in fresh:assert s==base[n],n;inherited+=1
 return dict(originalSourcesDigest=D(proj(p)),bindingDigest=D(edges),productDigest=D(facets),bindings=len(edges),productFacets=len(facets),setups=len(S),unavailableHistoricalAliasUses=retired,inherited=inherited)
S=load(Q);z=inputs(Q,S);assert all(br[k]==z[k]for k in ('originalSourcesDigest','bindingDigest','productDigest','bindings','productFacets','setups')),(br,z);assert H(B/'frozen')==br['native']==H(Q/'.lake/build/bin/patchelf')
(W/'base-verified.json').write_text(json.dumps(z,indent=2)+'\n')
if len(sys.argv)==1:print(z);sys.exit()
pin=sys.argv[1];assert C(P,'rev-parse','HEAD').decode().strip()==pin
A=load(P);assert set(A)==set(S);news=proj(P);prior=proj(Q);seeds={n[:-5].replace('/','.') for n in news if n.endswith('.lean')and news[n]!=prior.get(n)};fresh={n for n,s in A.items()if n in seeds or seeds.intersection(s['importArts'])}
z=inputs(P,A,S,fresh);log=(W/'native.log').read_text();assert 'Built patchelf:exe' in log and 'Build completed successfully' in log
for n in fresh:assert 'Built '+n+' (' in log,n
t=json.loads((P/'.lake/build/bin/patchelf.trace').read_text());msg=t['log'][0]['message'];pairs=t['inputs'][0];assert pairs[0]=='linkObjs';link={}
for name,dig in pairs[1]:
 a=Path(name);assert a.is_relative_to(P) and name in msg; assert Path(str(a)+'.hash').read_text().strip()==dig
 rel=a.relative_to(P);link[str(rel)]=H(a)
 if name.endswith('.c.o.export'):
  src=Path(name.removesuffix('.o.export'));mod=str(rel).removeprefix('.lake/build/ir/').removesuffix('.c.o.export').replace('/','.')
  if mod in fresh:assert 'Built '+mod+':c.o ' in log,mod
  else:assert H(Q/rel)==H(a),rel
  tr=json.loads(Path(name+'.trace').read_text());recorded,csig=tr['inputs'][0][1][0];assert Path(str(src)+'.hash').read_text().strip()==csig
  if mod in fresh:assert Path(recorded)==src
  if Path(recorded).is_file():assert H(Path(recorded))==H(src)
 else:assert H(Q/rel)==H(a),rel
z.update(source=pin,base=br['source'],baseReceipt=H(B/'bindings.json'),baseVerified=H(W/'base-verified.json'),fresh=sorted(fresh),seeds=sorted(seeds),native=H(W/'frozen'),sdkLean=H(sdk/'bin/lean'),sdkClang=H(sdk/'bin/clang'),linkInputs=link,buildLog=H(W/'native.log'));assert z['native']==H(P/'.lake/build/bin/patchelf')
(W/'bindings.pending').write_text(json.dumps(z,indent=2,sort_keys=True)+'\n');(W/'bindings.pending').rename(W/'bindings.json');print(z['source'],z['native'],len(link),z['bindings'],flush=True)
