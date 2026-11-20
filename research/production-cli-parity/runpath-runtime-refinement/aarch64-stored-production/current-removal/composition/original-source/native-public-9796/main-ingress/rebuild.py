"""Rebuild the argv proof on the original native-source proof world; preserve imported module facets."""
import argparse,hashlib,json,os,shutil,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for name in ('proofs','four','production','cli-library','lean','out'):
    p.add_argument('--'+name,type=Path,required=True)
a=p.parse_args();q=Path(__file__).resolve().parent;o=a.out.resolve()
o.mkdir(exist_ok=False)
pins=json.loads((q/'verification.json').read_text())['fresh']
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[o,a.proofs.resolve(),a.four.resolve(),a.production.resolve(),a.cli_library.resolve()])))
for name,rec in pins.items():
    target=o/(name+'.lean');src=q/target.name if (q/target.name).is_file() else q.parent/target.name
    shutil.copyfile(src,target)
    patch=q/(name+'.patch')
    if patch.is_file():
        with patch.open('rb') as inp:
            subprocess.run(['patch','-p1'],cwd=o,stdin=inp,check=True)
    assert hashlib.sha256(target.read_bytes()).hexdigest()==rec['source']
    subprocess.run([a.lean.resolve(),'-DwarningAsError=true','-o',name+'.olean',target.name],env=env,cwd=o,check=True)
    for ext,pin in rec['facets'].items():assert hashlib.sha256((o/(name+ext)).read_bytes()).hexdigest()==pin,(name,ext)
target=o/'MainSourceProbe.lean'
shutil.copyfile(q.parent/'PublicWitness.lean',target)
with (q/'MainSourceProbe.patch').open('rb') as inp:subprocess.run(['patch','-p1'],stdin=inp,cwd=o,check=True)
