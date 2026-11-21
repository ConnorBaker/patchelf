"""Replay the external proof graph on an already compiled and authenticated joined product tier."""
import argparse,gzip,json,os,subprocess as sp,sys,tempfile,shutil
from pathlib import Path
parse=argparse.ArgumentParser(description=__doc__)
for flag in ('repo','sdk-bin','peer','cli-repo'):parse.add_argument('--'+flag,required=True,type=Path)
parse.add_argument('--tmp-parent',default=Path('/dev/shm'),type=Path)
a=parse.parse_args();q=Path(__file__).resolve().parent;repo=a.repo.resolve();sdk=a.sdk_bin.resolve()
def run(argv,**kwargs):return sp.run(argv,cwd=repo,check=True,**kwargs)
with tempfile.TemporaryDirectory(prefix='joined-pkg-',dir=a.tmp_parent) as tmp:
 d=Path(tmp);(d/'logs').mkdir();w=d/'lib'
 pins=json.loads((q/'sources.json').read_text())
 for dest,revision in pins['inputs'].items():
  (d/dest).write_bytes(sp.check_output(['git','-C',repo,'show',revision]))
 run([sys.executable,q/'prepare.py',d]);shutil.copyfile(q/'ThreeCommands.lean',w/'ThreeCommands.lean')
 donor=a.peer.resolve(); ledger=json.loads(gzip.decompress((d/'peer.gz').read_bytes()))
 import hashlib
 for k,r in ledger.items():
  stem=Path(*k.split('.'))
  for e,h in {'.lean':r['source'],'.olean':r['artifact'],**r['facets']}.items():
   f=donor/stem.with_suffix(e);target=w/stem.with_suffix(e)
   assert hashlib.sha256(f.read_bytes()).hexdigest()==h,(k,e)
   target.parent.mkdir(exist_ok=True,parents=True)
   try:os.link(f.resolve(),target)
   except OSError:shutil.copyfile(f,target)
 run([sys.executable,q/'upper.py',d,sdk])
 assert json.load(gzip.open(d/'bindings.json.gz'))==json.load(gzip.open(q/'bindings.json.gz'))
 for task in ('mips','i386','bare'):run([sys.executable,q/'controls.py',repo,d,sdk,task])
 out=run([sys.executable,q/'audit.py',d,a.cli_repo.resolve()],capture_output=True).stdout
 assert json.loads(out)==json.loads((q/'native-and-cost.json').read_text())
