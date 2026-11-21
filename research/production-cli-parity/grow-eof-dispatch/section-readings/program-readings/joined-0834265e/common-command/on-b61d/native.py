"""Read the actual native inputs and the union of three source-qualified external clients."""
import gzip,json,hashlib,sys,subprocess as sp
from pathlib import Path
d,cli=map(Path,sys.argv[1:]);j=json.load(gzip.open(d/'bindings.json.gz'));n=json.load(gzip.open(d/'native.gz'))
assert n['revision']=='b61dc956d23b8caf5b8bed53e8d147a956021fec'
def cone(roots):
 done=set()
 def visit(k):
  if k in done:return
  done.add(k)
  for p in j[k]['direct']:visit(p)
 for k in roots:visit(k)
 return done
sets={'mipsGrouped':['GroupMain'],'i386Ordinary':['Standalone'],'mipsOrdinary':['PublicFile'],'sharedPair':['PackageCommands'],
      'pairAndLibrary':['PackageCommands','Patchelf'],'threeEndpoints':['GroupMain','Standalone','PublicFile'],
      'threeClient':['ThreeCommands'],'threeAndLibrary':['ThreeCommands','Patchelf']}
cost={}
for label,roots in sets.items():
 c=cone(roots);cost[label]=dict(modules=len(c),edges=sum(len(j[k]['direct']) for k in c),physical=sum(j[k]['physical']for k in c),nonblank=sum(j[k]['nonblank']for k in c))
assert set(j)==cone(['Patchelf','ThreeCommands','PublicWidthCases','CrossedCases'])
def sha(b):return hashlib.sha256(b).hexdigest()
src={};irs=[];missing=[];o=[]
for k in n['roots']:
 stem=k.replace('.','/')+'.lean'
 if k.startswith('Cli.'):
  s=sha(sp.check_output(['git','-C',cli,'show',n['cli']+':'+stem]));src[k]='external Cli package at '+n['cli']
 else:s=n['sources']['lean/'+stem];src[k]='native ledger'
 assert s==j[k]['source'],k
 assert cone([k])-{k}==set(n['setups'][k]['imports']),k
 if n['roots'][k]==j[k]['artifact']:o.append(k)
 vals=[v for p,v in n['artifacts'].items() if p.endswith('/lib/lean/'+stem[:-5]+'.ir')]
 if vals:assert vals==[j[k]['facets']['.ir']],k;irs.append(k)
 else:missing.append(k)
print(json.dumps(dict(product=n['revision'],cost=cost,native=n['native'],nativeSourceOriginCounts={key:list(src.values()).count(key)for key in set(src.values())},
                      nativeTransitiveSetupMatches=len(src),nativeImportedIRMatches=len(irs),nativeMissingIR=missing,nativeEqualOleans=o),sort_keys=True,indent=2))
