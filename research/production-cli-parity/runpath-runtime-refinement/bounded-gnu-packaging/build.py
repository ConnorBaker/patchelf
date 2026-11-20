"""Reconstruct the selected source and rebuild the complete affected dependency graph."""
import argparse
from functools import cache
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ap=argparse.ArgumentParser(description=__doc__)
for name in ('repo','out','parent-imports','lake','mathlib'):
    ap.add_argument('--'+name,type=Path,required=name in ('repo','out'))
ap.add_argument('--prepare-only',action='store_true')
ap.add_argument('--normal',action='store_true',help='Select the four-argument default successor and its stdlib proof.')
args=ap.parse_args()
here=Path(__file__).resolve().parent
repo=args.repo.resolve()
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=False)
parent=repo/'research/production-cli-parity/runpath-runtime-refinement/packaging-optional-role'
parent_src=out/'baseline'
def load(path):
    return json.loads(gzip.decompress(path.read_bytes()))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
roster=load(parent/'sources.json.gz')
expected=load(here/'sources.json.gz')
assert set(expected)==set(roster)|{"GNUPrefixMapping"} and len(roster)==415
subprocess.run([sys.executable,parent/'build.py','--repo',repo,'--out',parent_src,'--prepare-only'],check=True)
overlay=load(here/'changes.json.gz')
if args.normal:
    newer=load(here/'default-changes.json.gz')
    bound=load(here/'default-bindings.json.gz')
    assert set(newer)<=bound.keys()
    for name,row in bound.items():
        expected[name].update(source=row['source'],artifact=row['artifact'])
        assert set(expected[name]['deps'])==set(row['direct'])
    overlay.update(newer)
src=out/'source'
src.mkdir()
obj=out/'imports'
obj.mkdir()
for name,new in expected.items():
    row=roster.get(name)
    p=src/(name+'.lean')
    parent_file=parent_src/'source'/p.name
    if row:
        assert sha(parent_file)==row['source'],name
    p.write_bytes(overlay[name].encode() if name in overlay else parent_file.read_bytes())
    assert sha(p)==new['source'],name
if args.prepare_only:
    sys.exit()
if not args.mathlib or not args.lake:
    ap.error('compilation requires --lake and --mathlib')
@cache
def all_parents(name):
    return {name}.union(*(all_parents(d) for d in expected[name]['deps']))
done=set()
def build(name):
    if name in done:
        return
    row=expected[name]
    for dep in row['deps']:
        build(dep)
    p=obj/(name+'.olean')
    prior=args.parent_imports/p.name if args.parent_imports else None
    if not (all_parents(name)&overlay.keys()) and prior and prior.is_file() and sha(prior)==roster[name]['artifact']:
        p.symlink_to(prior.resolve())
    else:
        subprocess.run([args.lake.resolve(),'env','lean','-DwarningAsError=true','-DmaxHeartbeats=200000',
                        '-R',src,'-o',p,src/(name+'.lean')],cwd=args.mathlib.resolve(),
                       env=dict(os.environ,LEAN_PATH=str(obj)),check=True)
    done.add(name)
for name in expected:
    build(name)
print(json.dumps({'compiled':sum(not p.is_symlink() for p in obj.glob('*.olean')),'modules':len(done)}))
