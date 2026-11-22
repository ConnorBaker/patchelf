import argparse,concurrent.futures,gzip,hashlib,json,os,subprocess,sys
from pathlib import Path
ap=argparse.ArgumentParser(description='Verify actual native build source/facets, compiler bindings and AOT objects')
ap.add_argument('build',type=Path);ap.add_argument('--repository',type=Path,required=True);ap.add_argument('--output',type=Path)
args=ap.parse_args();S=args.build.resolve()
R=S/'product';P=R/'lean';L=P/'.lake/build/lib/lean';C=P/'.lake/packages/Cli';CL=C/'.lake/build/lib/lean'
sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
authority=args.repository.resolve()
identity=json.loads((S/'source.json').read_text())
head=identity['source']
assert head=='7a42dc63f01d38cd2071615a70e5900da80a5789'
setup=lambda n:json.loads((P/'.lake/build/ir'/Path(n.replace('.','/'))).with_suffix('.setup.json').read_text())if n.startswith('Patchelf')else json.loads((C/'.lake/build/ir'/Path(n.replace('.','/'))).with_suffix('.setup.json').read_text())
names=sorted(setup('Patchelf.Main')['importArts'])+['Patchelf.Main'];names=sorted(set(names))
records={};files={}
for n in names:
 root,lib,rev=(P,L,head)if n.startswith('Patchelf')else(C,CL,'7802da01beb530bf051ab657443f9cd9bc3e1a29')
 relative=Path(n.replace('.','/'));src=(root/relative).with_suffix('.lean');content=src.read_bytes()
 assert subprocess.check_output(['git','-C',(root if root==C else authority),'show',rev+':'+str(src.relative_to(root)if root==C else Path('lean')/src.relative_to(root))])==content,n
 facets={ext:sha((lib/relative).with_suffix(ext))for ext in ['.olean','.olean.private','.olean.server','.ir']if(lib/relative).with_suffix(ext).exists()}
 st=setup(n)
 arts={}
 for dep,paths in st['importArts'].items():
  assert dep in names,(n,dep)
  arts[dep]={}
  for v in paths:
   q=Path(v);key=str(q.relative_to(P));files.setdefault(key,sha(q));arts[dep][key]=files[key]
 records[n]={'source':str(src.relative_to(P)),'sourceSHA':sha(src),'physical':len(content.splitlines()),'nonblank':sum(bool(x.strip())for x in content.splitlines()),'facets':facets,'setup':st,'setupSHA':sha((P/'.lake/build/ir'/relative).with_suffix('.setup.json')if n.startswith('Patchelf')else(C/'.lake/build/ir'/relative).with_suffix('.setup.json')),'compilerBindings':arts}
env=os.environ.copy();env['LEAN_PATH']=str(CL)+':'+str(L)
def deps(n):
 src=P/records[n]['source'];v=subprocess.check_output([sdk/'lean','--deps',src],env=env,text=True)
 out=[]
 for line in v.splitlines():
  q=Path(line)
  if str(q).startswith(str(L)+'/'):out.append(str(q.relative_to(L)).removesuffix('.olean').replace('/','.'))
  elif str(q).startswith(str(CL)+'/'):out.append(str(q.relative_to(CL)).removesuffix('.olean').replace('/','.'))
 return n,sorted(set(out))
for n,ds in concurrent.futures.ThreadPoolExecutor(8).map(deps,names):
 assert set(ds)<=set(names),(n,ds)
 assert set(ds)<=set(records[n]['compilerBindings']),(n,ds)
 records[n]['direct']=ds
# Count measured .o/archive files; an inspected archive member is not an extra linker argument.
objects={}
for root in [P/'.lake/build',C/'.lake/build']:
 for p in root.rglob('*'):
  if p.is_file() and any(p.name.endswith(e)for e in ['.o','.o.export','.o.noexport','.a']):objects[str(p.relative_to(P))]=sha(p)
for n,r in records.items():
 root=P if n.startswith('Patchelf')else C
 c=(root/'.lake/build/ir'/Path(n.replace('.','/'))).with_suffix('.c')
 r['generatedC']=sha(c)if c.exists()else None
base=identity['base']
result={'source':head,'base':base,'Cli':'7802da01beb530bf051ab657443f9cd9bc3e1a29','native':sha(P/'.lake/build/bin/patchelf'),'sdk':{'lean':sha(sdk/'lean'),'lake':sha(sdk/'lake'),'version':subprocess.check_output([sdk/'lean','--version'],text=True).strip()},'cost':{'modules':len(records),'physical':sum(v['physical']for v in records.values()),'nonblank':sum(v['nonblank']for v in records.values()),'directEdges':sum(len(v['direct'])for v in records.values()),'compilerBindings':sum(len(v['compilerBindings'])for v in records.values()),'objects':len(objects)},'modules':records,'objects':objects,'files':files}
trace=P/'.lake/build/bin/patchelf.trace'
result['linkTrace']=json.loads(trace.read_text())if trace.exists()else None
numstat=subprocess.check_output(['git','-C',authority,'diff','--numstat',base,head,'--','lean/Patchelf','lean/Main.lean','lean/Patchelf.lean'],text=True).splitlines()
added=sum(int(row.split('\t')[0])for row in numstat);deleted=sum(int(row.split('\t')[1])for row in numstat)
parentLedger=authority/'research/denotation/page-tail/soname/mixed/ordered-cuts/declared-storage/operation-retention/original-load-tail/installed-unload/prewrite/combined-49b/main.json.gz'
assert sha(parentLedger)=='06064f162625b6bafadb852bf13729f04842e87ae530748f11601e78e57dc851'
parent=json.loads(gzip.decompress(parentLedger.read_bytes()));assert parent['source']==base
prior=parent['cost']['physical']
newModules=len(set(records)-set(parent['modules']))
result['candidateDiff']={'additions':added,'deletions':deleted,'net':added-deleted,'newProductModules':newModules,'priorMainPhysical':prior,'derivation':'Git diff --numstat base..source on production Lean sources, excluding test fixture/runner changes; prior authenticated147-module Main ledger06064f16; newly imported modules counted explicitly, pinned Cli unchanged'}
with gzip.open(args.output or S/'main.json.gz','wt')as f:json.dump(result,f,sort_keys=True)
print(result['cost'])
