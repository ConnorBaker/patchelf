"""Compile the source-only validation producer over the explicitly verified parent."""
import argparse, hashlib, json, os, shutil, subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--sdk',type=Path,required=True)
p.add_argument('--imports',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
p.add_argument('files',type=Path,nargs='*')
a=p.parse_args(); here=Path(__file__).resolve().parent; out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
parent=json.loads((here/'parent-ledger.json').read_text())
for m,v in parent['modules'].items():
    f=a.imports.joinpath(*m.split('.')).with_suffix('.olean')
    if H(f)!=v['artifactSha']:raise RuntimeError('Parent artifact mismatch: '+m)
lib=out/'imports';shutil.copytree(a.imports.resolve(),lib,symlinks=False)
src=out/'source';shutil.copytree(here/'source',src)
env=dict(os.environ,LEAN_PATH=str(lib)); lean=a.sdk.resolve()/'bin/lean'
for m in (here/'order.txt').read_text().split():
    subprocess.run([lean,'-DwarningAsError=true','-o',lib/(m+'.olean'),src/(m+'.lean')],cwd=src,env=env,check=True)
if a.files:
    shutil.copyfile(here/'PublishedCases.lean',src/'PublishedCases.lean')
    outputs=out/'predicted';outputs.mkdir()
    before={str(f.resolve()):H(f)for f in a.files}
    subprocess.run([lean,'-DwarningAsError=true','--run',src/'PublishedCases.lean',outputs,*[f.resolve()for f in a.files]],cwd=src,env=env,check=True)
    if any(H(Path(f))!=h for f,h in before.items()):raise RuntimeError('Input changed')
