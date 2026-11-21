"""python3 replay.py GIT_REPO SDK_BIN MATCHED_ECBF_LOWER"""
import gzip, hashlib, json, os, shutil, subprocess, sys, tarfile, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
repo,sdk,old=map(lambda p:Path(p).resolve(),sys.argv[1:])
p=(here/'product.pin').read_text().strip()
def ledger(name):return json.loads(gzip.decompress((here/name).read_bytes()))
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def git(name):return subprocess.check_output(['git','-C',repo,'show',p+':'+name])
def env(lower):return {**os.environ,'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(lower)}
def verify(base,records):
 for k,r in records.items():
  path=k.replace('.','/')
  for ext,h in {'.lean':r['source'],**r['facets']}.items():
   assert sha(base/(path+ext))==h,(k,ext)
  deps=subprocess.check_output([sdk/'lean','--deps',base/(path+'.lean')],env=env(base),cwd=base,text=True)
  hits={q.relative_to(base).with_suffix('').as_posix().replace('/','.') : sha(q) for q in map(Path,deps.splitlines()) if q.is_relative_to(base)}
  assert hits==r['direct'],k
parent=ledger('parent.json.gz'); verify(old,parent)
with tempfile.TemporaryDirectory() as td:
 d=Path(td);lib=d/'src';lib.mkdir()
 change=['Patchelf.Elf.MixedPathSpelling','Patchelf.CLI.Flags','Patchelf.Main']
 for k,r in parent.items():
  b=k.replace('.','/');f=lib/(b+'.lean');f.parent.mkdir(exist_ok=True,parents=True)
  if k in change:f.write_bytes(git('lean/'+b+'.lean'))
  else:
   for ext in ['.lean',*r['facets']]:
    (lib/(b+ext)).symlink_to(old/(b+ext))
 (d/'version').write_bytes(git('version'))
 for k in change+['Guard','Observed','Closure']:
  b=k.replace('.','/')
  if k not in change:shutil.copyfile(here/(k+'.lean'),lib/(b+'.lean'))
  subprocess.run([sdk/'lean','-DwarningAsError=true','-o',b+'.olean',b+'.lean'],env=env(lib),cwd=lib,check=True)
 verify(lib,ledger('selected.json.gz'))
 for k in ['Observed','Closure']:subprocess.run([sdk/'leanchecker',k],env=env(lib),cwd=lib,check=True)
 with tarfile.open(here/'inputs.tar.gz') as t:t.extractall(d,filter='data')
 first=sha(d/'first');subprocess.run([sys.executable,here/'inject.py'],cwd=d,check=True)
 hashes=json.loads((here/'normal-bytes.json').read_text())
 for base,log in [(old,'old.log'),(lib,'src.log')]:
  actual=subprocess.check_output([sdk/'lean','--run',here/'Calls.lean','original','split','disjoint','coherent-29','partial-29'],cwd=d,env=env(base))
  assert all(sha(d/f)==h for f,h in hashes.items())
  assert actual==(here/log).read_bytes() and sha(d/'first')==first,log
 print('PASS original and candidate bindings, strict roots, two kernels, ten normal calls and alternate-only discriminator per build')
