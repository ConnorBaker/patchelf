"""Replay on the exact cee normal 146-module lower and the pinned 4.29.1 SDK."""
import argparse,gzip,json,hashlib,os,subprocess as sp,shutil,tarfile,tempfile
from pathlib import Path
from graphlib import TopologicalSorter
P=Path(__file__).resolve().parent
args=argparse.ArgumentParser()
for key in ['repo','sdk','lower']:args.add_argument('--'+key,type=Path,required=True)
args.add_argument('--guest-kit',type=Path,help='directory containing recover.py')
args.add_argument('--verified',type=Path,help='verify an existing complete candidate instead of recompiling its reverse')
a=args.parse_args();src=a.repo.resolve();sdk=a.sdk.resolve();base=a.lower.resolve()
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
unzip=lambda f:json.load(gzip.open(P/f))
old=unzip('parent.gz');new=unzip('candidate.gz');full=unzip('public.gz')
commit='393ead18a08b7be5b57914ebd5a65194e80cd132'
fixtures='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/registered-batch/native-ceeccc32/grouped-inputs.tar.gz'
with tempfile.TemporaryDirectory(prefix='add-suffix-replay-')as tmp:
 d=Path(tmp);w=d/'work';w.mkdir();env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(w))
 def run(argv,wd=w):sp.run(list(map(str,argv)),cwd=wd,env=env,check=True)
 for n,z in old.items():
  x=Path(*n.split('.'));(w/x).parent.mkdir(exist_ok=True,parents=True)
  for e,h in {'.lean':z['source'],**z['facets']}.items():
   f=Path(str(base/x)+e);assert sha(f)==h,(n,e);dst=Path(str(w/x)+e);shutil.copyfile(f,dst)
 (d/'version').write_bytes(sp.check_output(['git','-C',src,'show',commit+':version']))
 with tarfile.open(P/'external.tar.gz')as t:t.extractall(w,filter='data')
 changed=set()
 for n in TopologicalSorter({k:v['direct'] for k,v in full.items()}).static_order():
  z=full[n];x=Path(*n.split('.'));f=w/x.with_suffix('.lean')
  if n in old and z['source']!=old[n]['source']:
   f.write_bytes(sp.check_output(['git','-C',src,'show',commit+':lean/'+str(x)+'.lean']))
  assert sha(f)==z['source'],n
  if a.verified:
   for e in z['facets']:shutil.copyfile(Path(str(a.verified.resolve()/x)+e),Path(str(w/x)+e))
  elif n not in old or z['source']!=old[n]['source'] or set(z['direct'])&changed:
   changed.add(n);run([sdk/'lean','-DwarningAsError=true','-o',x.with_suffix('.olean'),x.with_suffix('.lean')])
  for e,h in z['facets'].items():assert sha(Path(str(w/x)+e))==h,(n,e)
  deps=sp.check_output([sdk/'lean','--deps',x.with_suffix('.lean')],cwd=w,env=env,text=True).splitlines()
  edges={str(Path(y).relative_to(w).with_suffix('')).replace('/','.'):sha(Path(y)) for y in deps if Path(y).is_relative_to(w)}
  assert edges==z['direct'],n
 for mod in ['SlotPackage','SuffixRead']:run([sdk/'leanchecker',mod])
 (d/'fixtures.tar.gz').write_bytes(sp.check_output(['git','-C',src,'show','b7fcc6ba2:'+fixtures]))
 with tarfile.open(d/'fixtures.tar.gz')as t:
  for f in ['data/add-needed-anchor.2','data/add-needed-anchor-stripped.2','data/libfoo.so','data/libbar.so']:t.extract(f,d,filter='data')
 run([sdk/'lean',P/'Run.lean'],d);run([sdk/'lean','--run',P/'PublicCases.lean',*sorted((d/'data').glob('*.2'))],d)
 assert json.loads(sp.check_output(['python3',P/'original.py'],cwd=d))==json.loads((P/'original.json').read_text())
 if a.guest_kit:
  run(['python3',a.guest_kit.resolve()/'recover.py',d/'guestkit','usr/bin/qemu-i386-static','cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2','cross-i386/prefix/usr/i686-linux-gnu/lib/libc.so.6'],d)
  assert json.loads(sp.check_output(['python3',P/'guest.py'],cwd=d))==json.loads((P/'guests.json').read_text())
 print('Verified complete source/facet/edge bindings, public and mapped-name kernels, two complete ordinary files and four negative qualifications.')
