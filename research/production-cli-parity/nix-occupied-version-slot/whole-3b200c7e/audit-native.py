from pathlib import Path
import hashlib,sys,subprocess,json,re
from functools import cache
W=Path(__file__).resolve().parent
P=W/'repo/lean'
B=Path('/tmp/patchelf-f676-generalized-product-uwcr7cy3')
Q=B/'repo/lean'
C=Path('/tmp/patchelf-independent-verneed-link-I4UM2I39')
SDK=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64'
@cache
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def G(path,*a):return subprocess.check_output(['git','-C',path,*a])
def D(o):return hashlib.sha256(json.dumps(o,sort_keys=True).encode()).hexdigest()
proof=json.loads((B/'product-bindings.json').read_bytes())
pin=proof['source'];assert pin=='3b200c7e791511b3f1fc46be31d098f521ac789b' and G(P,'rev-parse','HEAD').decode().strip()==pin
for name,dig in proof['sourceInputs'].items():
 assert (P/name).read_bytes()==G(P,'show',pin+':lean/'+name) and H(P/name)==dig==H(Q/name),name
assert H(SDK/'bin/lean')==proof['sdkLeanSha']
setups={d['name']:d for f in (P/'.lake/build/ir').rglob('*.setup.json') for d in [json.loads(f.read_bytes())]}
assert set(setups)==set(proof['modules'])
edges=[];facets=[];obj={};diffC=[];summary=[]
for n,row in sorted(proof['modules'].items()):
 name=n.replace('.','/');s=setups[n];assert row['sourceSha']==H(P/(name+'.lean'))
 for ext,dig in row['facets'].items():
  pre='.lake/build/ir/' if ext.startswith('.c') else '.lake/build/lib/lean/'
  assert H(P/(pre+name+ext))==dig==H(Q/(pre+name+ext)),(n,ext)
  facets.append((n,ext,dig))
 local=[]
 for dep,paths in s['importArts'].items():
  pre='.lake/packages/Cli/.lake/build/lib/lean' if dep.startswith('Cli.') else '.lake/build/lib/lean'
  for original in paths:
   o=Path(original);f=P/pre/Path(*dep.split('.')[:-1])/o.name;z=H(f);assert H(o)==z
   local.append([dep,o.name,z]);edges.append((n,dep,o.name,z))
 assert local==row['compilerImports'],n
assert D(edges)==proof['bindingDigest'] and len(edges)==proof['compilerBindings']
trace=json.loads((P/'.lake/build/bin/patchelf.trace').read_bytes());entry=trace['inputs'][0];assert entry[0]=='linkObjs';log=(W/'reverse.log').read_text()
assert 'Built patchelf:exe' in log and 'Build completed successfully' in log
for fs,lsig in entry[1]:
 f=Path(fs);rel=f.relative_to(P);assert (f.with_name(f.name+'.hash')).read_text().strip()==lsig
 assert str(f) in trace['log'][0]['message']
 old=Q/rel;prior=C/'repo/lean'/rel;item={'sha256':H(f),'lake':lsig,'f676SHA256':H(prior) if prior.exists() else None}
 if f.name.endswith('.c.o.export'):
  t=json.loads(Path(str(f)+'.trace').read_bytes());origin,csig=t['inputs'][0][1][0]
  cp=Path(str(f).removesuffix('.o.export')); assert H(cp)==H(Path(origin))==H(Q/cp.relative_to(P))
  assert Path(str(cp)+'.hash').read_text().strip()==csig
  if '/.lake/packages/' not in str(f): assert ':c' in t['inputs'][0][0]
  if not old.exists():
   name=t['inputs'][0][0].removesuffix(':c');assert 'Built '+name+':c.o ' in log,(str(rel),name);summary.append(name)
  else: assert H(old)==H(f),rel
  prev=C/'repo/lean'/cp.relative_to(P)
  if prev.exists() and H(prev)!=H(cp):diffC.append(str(cp.relative_to(P)))
  item.update(source=str(cp.relative_to(P)),sourceSHA256=H(cp))
 else: assert H(f)==H(old)
 obj[str(rel)]=item
assert len(summary)==len(re.findall(r'Built .*?:c\.o ',log)),summary
binary=H(W/'frozen');assert binary==H(P/'.lake/build/bin/patchelf')
assert H(Q/'.lake/build/lib/libpatchelf_posix.a')==H(P/'.lake/build/lib/libpatchelf_posix.a')
assert not (Q/'.lake/build/bin/patchelf').exists()
(W/'link-inputs.json').write_text(json.dumps({'inputs':obj,'trace':trace,'freshCObjects':sorted(summary),'generatedCDiffVsF676':diffC,'objectDifferencesVsF676':[n for n,v in obj.items() if v['f676SHA256']!=v['sha256']]},indent=2)+'\n')
data={'source':pin,'base':json.loads((C/'bindings.json').read_bytes())['source'],'native':binary,'nativeMatchesF676':binary==H(C/'frozen'),'sourceInputs':len(proof['sourceInputs']),'originalSourcesDigest':D(proof['sourceInputs']),'proofReceiptSource':proof['source'],'proofReceiptSha256':H(B/'product-bindings.json'),'sourceFacetsHeld':len(facets),'setups':len(setups),'bindings':len(edges),'bindingDigest':D(edges),'fresh':sorted(summary),'freshKind':'native C objects, copied Lean proof product did not need re-elaboration','inherited':len(setups)-len(summary),'freshProofModulesComparedToE50':proof['fresh'],'linkObjectsAndArchives':len(obj),'linkInputsSHA256':H(W/'link-inputs.json'),'SDKLeanSha256':H(SDK/'bin/lean'),'compilerSha256':H(SDK/'bin/clang'),'frozenProofTreeUnchanged':True,'unchangedFFI':H(P/'.lake/build/lib/libpatchelf_posix.a')}
tmp=W/'bindings.pending.json';tmp.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n');tmp.replace(W/'bindings.json')
print(json.dumps(data))
