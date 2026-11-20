"""Freshly rebuild the certified byte result from the previous archive and its exact source delta."""
from pathlib import Path
from graphlib import TopologicalSorter
import argparse, gzip, hashlib, json, os, subprocess, tarfile
ap=argparse.ArgumentParser()
for arg in ('project','sdk','out'):ap.add_argument('--'+arg,type=Path,required=True)
a=ap.parse_args();here=Path(__file__).resolve().parent;pr=a.project.resolve();sdk=a.sdk.resolve()
assert subprocess.check_output(['git','-C',pr,'rev-parse','HEAD'],text=True).strip()=='caad499af441e7108402cb4fdd3e4e5f63b9fea0'
out=a.out.resolve();out.mkdir(parents=True,exist_ok=False);files=out/'src';files.mkdir();obj=out/'olean';obj.mkdir()
for archive in [here.parent/'role-aware-091/sources.tar.gz',here.parent/'occupied-754/source-delta.tar.gz']:
 with tarfile.open(archive,'r:gz') as bundle:
  for item in bundle:
   assert Path(item.name).name==item.name and item.name.endswith('.lean') and item.isfile()
   (files/item.name).write_bytes(bundle.extractfile(item).read())
expected=json.load(gzip.open(here/'host-bindings.json.gz'))
modules={f.stem:f for f in files.glob('*.lean')};assert modules.keys()==expected.keys()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert all(sha(f)==expected[n]['source'] for n,f in modules.items())
deps={n:{token for line in f.read_text().splitlines() if line.startswith('import ') for token in line.split()[1:] if token in modules} for n,f in modules.items()}
env={k:os.environ[k] for k in ('HOME','PATH')};env['LEAN_PATH']=os.pathsep.join(map(str,(obj,pr/'.lake/build/lib/lean',pr/'.lake/packages/Cli/.lake/build/lib/lean')))
for n in TopologicalSorter(deps).static_order():
 subprocess.run([sdk/'bin/lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-j1','-o',obj/(n+'.olean'),modules[n].name],cwd=files,env=env,check=True)
