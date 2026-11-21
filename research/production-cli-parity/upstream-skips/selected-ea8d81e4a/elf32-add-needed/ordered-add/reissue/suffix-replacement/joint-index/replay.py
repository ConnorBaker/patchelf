"""Verify b69 against the pinned normal product, then check its source-qualified commands."""
from pathlib import Path
from graphlib import TopologicalSorter
import argparse,gzip,json,hashlib,os,shutil,subprocess as sp,tarfile,tempfile
a=argparse.ArgumentParser()
for k in ['repo','lower','sdk']:a.add_argument('--'+k,type=Path,required=True)
a.add_argument('--verified',type=Path);a=a.parse_args();pkg=Path(__file__).resolve().parent
repo=a.repo.resolve();sdk=a.sdk.resolve();lower=a.lower.resolve()
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def blob(ref,file):return sp.check_output(['git','-C',repo,'show',ref+':'+file])
base='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add'
prev=base+'/reissue/suffix-replacement'
r=json.load(gzip.open(pkg/'bindings.gz'));product=json.load(gzip.open(pkg/'main.gz'))
with tempfile.TemporaryDirectory(prefix='joint-suffix-public-') as t:
 d=Path(t);w=d/'work';w.mkdir(); env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+':'+os.environ['PATH'])
 def run(argv,wd=w):sp.run(list(map(str,argv)),check=True,cwd=wd,env=env)
 def unpack(buf,where,sub=None):
  import io
  with tarfile.open(fileobj=io.BytesIO(buf))as z:
   for f in z:
    if sub is None or f.name in sub:z.extract(f,where,filter='data')
 unpack(blob('fb861f831',prev+'/external.tar.gz'),w)
 unpack((pkg/'changed.tar.gz').read_bytes(),w)
 (d/'version').write_bytes(blob('b69ced876','version'))
 for n in TopologicalSorter({k:z['direct'] for k,z in r.items()}).static_order():
  x=Path(*n.split('.'));f=w/x.with_suffix('.lean');z=r[n]
  if n in product:
   assert z==product[n];f.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(lower/x.with_suffix('.lean'),f)
   for e in z['facets']:shutil.copyfile(Path(str(lower/x)+e),Path(str(w/x)+e))
  elif a.verified:
   for e in z['facets']:shutil.copyfile(Path(str(a.verified.resolve()/x)+e),Path(str(w/x)+e))
  else:run([sdk/'lean','-DwarningAsError=true','-o',x.with_suffix('.olean'),x.with_suffix('.lean')])
  assert sha(f)==z['source'],n
  for e,b in z['facets'].items():assert sha(Path(str(w/x)+e))==b,(n,e)
  deps={str(Path(y).relative_to(w).with_suffix('')).replace('/','.'):sha(Path(y)) for y in sp.check_output([sdk/'lean','--deps',x.with_suffix('.lean')],env=env,cwd=w,text=True).splitlines() if Path(y).is_relative_to(w)}
  assert deps==z['direct'],n
 run([sdk/'leanchecker','SlotPackage']);run([sdk/'leanchecker','SuffixRead'])
 unpack(blob('8a75c8d33',base+'/reissue/ordered-cursor/replacement/fixtures.tar.gz'),d/'prior')
 unpack((pkg/'controls.tar.gz').read_bytes(),d)
 for p in (d/'prior').glob('add-needed-anchor*.2'):shutil.copyfile(p,d/'data'/p.name)
 names=['add-needed-anchor.2','add-needed-anchor-stripped.2','witnessed','witnessed.split','witnessed-plain.split','witnessed.no-common']
 env['PACKAGE_CASES']=';'.join('data/'+n for n in names);run([sdk/'lean',pkg/'JointCases.lean'],d)
 for n,b in json.loads((pkg/'outputs.json').read_text()).items():assert sha(d/'data'/(n+'.normal'))==b,n
 env['PACKAGE_CASES']=';'.join(map(str,sorted((d/'prior').glob('*.2'))));run([sdk/'lean',pkg/'Prior.lean'],d)
 print('Verified b69 complete bindings, two kernels, actual normal publications and three exact prior files.')
