"""Strictly rebuild the reader proof with a built patchelf checkout and pinned SDK."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
for key in ('sdk', 'product', 'out'):
    p.add_argument('--'+key, required=True, type=Path)
p.add_argument('--pair', action='append', nargs=2, default=[])
args = p.parse_args()
home = Path(__file__).resolve().parent
files = home/'source'
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
paths = [out, args.product/'.lake/build/lib/lean', args.product/'.lake/packages/Cli/.lake/build/lib/lean']
env = os.environ | {'LEAN_PATH':os.pathsep.join(str(x.resolve()) for x in paths)}
lean = str((args.sdk/'bin/lean').resolve())
rows = json.loads((home/'closure.json').read_text())
for key, group in rows.items():
    for label, rec in group.items():
        src = (files if key == 'research' else args.product)/rec['path']
        assert hashlib.sha256(src.read_bytes()).hexdigest() == rec['sha256'], label
for m in ['AuxiliaryFoldEq','FreshPool','PoolRecords','ParentFold','ParentTransport','RolePool','Observe']:
    subprocess.run([lean,'-j1','-DwarningAsError=true','-o',out/(m+'.olean'),m+'.lean'],cwd=files,env=env,check=True)
for x,y in args.pair:
    subprocess.run([lean,'-j1','--run','Observe.lean',Path(x).resolve(),Path(y).resolve()],cwd=files,env=env,check=True)
