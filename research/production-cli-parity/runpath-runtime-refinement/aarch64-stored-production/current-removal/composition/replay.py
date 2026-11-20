"""Recheck the source-only composition against a built production project."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

p = argparse.ArgumentParser(__doc__)
p.add_argument('--lean', type=Path, required=True)
p.add_argument('--imports', type=Path, required=True)
p.add_argument('--ordered', type=Path, required=True, help='ordered-dynamic-strings at b37915de')
p.add_argument('--out', type=Path, required=True)
p.add_argument('--positive', action='append', nargs=2, default=[], metavar=('ELF','REQUEST'))
p.add_argument('--negative', action='append', nargs=2, default=[], metavar=('ELF','REQUEST'))
a = p.parse_args()
a.out.mkdir(parents=True, exist_ok=False)
out = a.out.resolve()
source = Path(__file__).resolve().parent
environment = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out),str(a.imports.resolve())]))
compiler = str(a.lean.resolve())
record = {'compiler':subprocess.check_output([compiler,'--version'],text=True).strip(),'modules':{},'cases':[]}
ordered = ['FrozenFold','FrozenObservation','PreparedEffect']
for name in ['Restore','Compose','Sequence',*ordered,'SequenceMeaning','Witness']:
    path = out / (name+'.lean')
    shutil.copyfile((a.ordered if name in ordered else source) / path.name,path)
    subprocess.run([compiler,'-DwarningAsError=true','-o',name+'.olean',path.name],cwd=out,env=environment,check=True)
    record['modules'][name] = hashlib.sha256(path.read_bytes()).hexdigest()
for expect, cases in [(True,a.positive),(False,a.negative)]:
    for file, text in cases:
        target = Path(file).resolve()
        original = hashlib.sha256(target.read_bytes()).hexdigest()
        r = subprocess.run([compiler,'--run','Witness.lean',str(target),text],cwd=out,env=environment,capture_output=True,text=True,timeout=120)
        if expect != (r.returncode == 0) or hashlib.sha256(target.read_bytes()).hexdigest() != original:
            raise RuntimeError((target,text,r.returncode,r.stdout,r.stderr))
        record['cases'].append({'sha256':original,'request':text,'status':r.returncode,'stdout':r.stdout,'stderr':r.stderr})
(out/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
