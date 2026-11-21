"""Replay two literal ordinary entrypoints on a verified warm c92 compiler prefix."""
import argparse,gzip,json,os,shutil,subprocess,tarfile,tempfile
from pathlib import Path
from report import report
from bind import changed,digest
import makecase
k=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
for x in ['repo','sdk','donor']:parser.add_argument('--'+x,required=True,type=Path)
parser.add_argument('--qemu',type=Path);parser.add_argument('--sysroot',type=Path)
a=parser.parse_args();repo,sdk,donor=[p.resolve() for p in (a.repo,a.sdk,a.donor)]
pin='60b7a54952d08347531d662c970cd221f89cf5c8'
def show(rev,path):return subprocess.check_output(['git','-C',repo,'show',rev+':'+str(path)])
mods={'Patchelf.Main','Patchelf.CLI.Flags','Patchelf.Elf.MixedPathSpelling'}
with tempfile.TemporaryDirectory(prefix='retained-provider-') as t:
 d=Path(t);stage=d/'selected';stage.mkdir();c=d/'cases';c.mkdir()
 with tarfile.open(k/'fixtures.tar.gz') as ar: ar.extractall(c,filter='data')
 base=json.load(gzip.open(k/'baseline-bindings.json.gz'));goal=json.load(gzip.open(k/'selected-bindings.json.gz'))
 for n,r in base.items():
  f=Path(n.replace('.','/')+'.lean')
  assert digest(donor/f)==r['source']
  if n.startswith('Patchelf.'):assert (donor/f).read_bytes()==show('c92c8d143','lean/'+str(f))
  for ext,h in {'.olean':r['artifact'],**r['facets']}.items():
   s=f.with_suffix(ext);assert digest(donor/s)==h,(n,ext)
   if n not in mods:
    dst=stage/s;dst.parent.mkdir(parents=True,exist_ok=True);dst.symlink_to(donor/s)
 (d/'version').write_bytes(show(pin,'version'))
 for n in ['Patchelf.Elf.MixedPathSpelling','Patchelf.CLI.Flags','Patchelf.Main']:
  f=Path(n.replace('.','/')+'.lean');dst=stage/f;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(show(pin,'lean/'+str(f)))
  subprocess.run([sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],cwd=stage,env={**os.environ,'LEAN_PATH':str(stage)},check=True)
 assert changed(repo,sdk,stage,dict(base),pin)==goal
 shutil.copy(k/'grid.py',d/'grid.py')
 subprocess.run(['python3',d/'grid.py'],check=True);makecase.extra(d)
 golden=json.loads((k/'cases.json').read_text())
 for role,prefix in [('baseline',donor),('selected',stage)]:
  makecase.manifest(d,role);tab=d/(role+'.tsv')
  env={**os.environ,'LEAN_PATH':str(prefix),'PROVIDER_CASES':str(tab)}
  for kind,argv in [('grid',[k/'Batch.lean']),('observe',['--run',k/'Observe.lean',tab])]:
   with (d/(kind+'-'+role+'.log')).open('w') as stream:
    subprocess.run([sdk/'lean',*argv],check=True,env=env,stdout=stream,stderr=subprocess.STDOUT,cwd=d)
  assert report(d,role)==golden[role],role
 if (a.qemu is None)!=(a.sysroot is None):parser.error('supply --qemu and --sysroot together')
 if a.qemu:
  q=c/'kit/usr/bin/qemu-i386-static';q.parent.mkdir(parents=True);q.symlink_to(a.qemu.resolve())
  l=c/'kit/cross-i386/prefix/usr/i686-linux-gnu';l.parent.mkdir(parents=True);l.symlink_to(a.sysroot.resolve())
  shutil.copy(k/'guests.py',d/'guests.py')
  got=json.loads(subprocess.check_output(['python3',d/'guests.py']));assert got==json.loads((k/'guest-original.json').read_text())
 print('Verified both 51-command Main matrices and all source/diagnostic/output/observer bindings.')
