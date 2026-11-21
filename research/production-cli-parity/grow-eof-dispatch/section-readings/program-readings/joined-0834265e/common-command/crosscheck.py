"""Verify the exact proof source, overlapping compiler inputs and independent native membership."""
import argparse,gzip,hashlib,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--i386',type=Path,required=True);p.add_argument('--mips',required=True);p.add_argument('--native',required=True)
args=p.parse_args()
def git(spec):
 return json.loads(gzip.decompress(subprocess.check_output(['git','-C',args.repo.resolve(),'show',spec])))
def normal(r):
 if 'artifact' in r:return r
 f=r['facets'].copy();a=f.pop('.olean')
 return dict(source=r['source'],artifact=a,facets=f,direct=r['direct'],physical=r['physical'],nonblank=r['nonblank'])
a=json.load(gzip.open(args.i386));b={k:normal(r) for k,r in git(args.mips).items()};n=git(args.native)
shared=set(a)&set(b)
def bound_keys(rows):
 result={}
 def bind(k):
  if k not in result:
   r=rows[k]
   operands={c:bind(c) for c in r['direct']}
   assert r['direct']=={c:rows[c]['artifact'] for c in operands}
   result[k]=hashlib.sha256(json.dumps((k,r,operands),sort_keys=True).encode()).hexdigest()
  return result[k]
 for k in rows:bind(k)
 return result
ka,kb=bound_keys(a),bound_keys(b)
identical={k for k in shared if ka[k]==kb[k]}
conflicts={k:sorted(v for v in a[k] if a[k][v]!=b[k][v]) for k in sorted(shared-identical)}
indexed={ka[k]:v for k,v in a.items()}|{kb[k]:v for k,v in b.items()}
sourceOnly={(k,v['source']):v for k,v in a.items()}|{(k,v['source']):v for k,v in b.items()}
u=a;types=set(n['roots']);assert all(k in u and (k not in b or k in identical) for k in types)
assert n['revision']=='0834265e405e6e8a8ccaab78c8fdb642c58a1a6c'
missingIR=[];checked_ir=[];src=[];artifacts=[]
for k in sorted(types):
 r=u[k]
 if k.startswith('Patchelf'):
  f=k.replace('.','/');assert n['sources']['lean/'+f+'.lean']==r['source'];src.append(k)
 suffix='/lib/lean/'+k.replace('.','/')+'.ir'
 hits=[v for p,v in n['artifacts'].items() if p.endswith(suffix)]
 if hits:
  assert hits==[r['facets']['.ir']],k
  checked_ir.append(k)
 else:missingIR.append(k)
 ancestors=set();todo=list(r['direct'])
 while todo:
  c=todo.pop()
  if c not in ancestors:ancestors.add(c);todo.extend(u[c]['direct'])
 assert set(n['setups'][k]['imports'])==ancestors,k
 if r['artifact']==n['roots'][k]:artifacts.append(k)
for k,r in u.items():assert r['direct']=={c:u[c]['artifact'] for c in r['direct']},k
def stats(x):
 return dict(modules=len(x),edges=sum(len(r['direct']) for r in x.values()),physical=sum(r['physical'] for r in x.values()),nonblank=sum(r['nonblank'] for r in x.values()))
print(json.dumps(dict(product=n['revision'],native=n['native'],cli=n['cli'],i386AndLibrary=stats(a),mips=stats(b),sameCompiler=stats({k:a[k] for k in identical}),homonyms=conflicts,versionedDAG=stats(indexed),distinctSourceModules=len(sourceOnly),distinctSourcePhysical=sum(r['physical'] for r in sourceOnly.values()),nativeSetupMatches=len(types),matchedProductSources=len(src),matchedImportedIR=len(checked_ir),missingIR=missingIR,matchedOleanAcrossCompilers=artifacts),indent=2))
