"""Reconstruct the selected source election on the verified packaging parent."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import cache
from graphlib import TopologicalSorter
import gzip
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys

args = argparse.ArgumentParser(description=__doc__)
for key in ('repo', 'out', 'lake', 'mathlib', 'parent-imports'):
    args.add_argument('--'+key, type=Path, required=key in ('repo','out'))
args.add_argument('--prepare-only', action='store_true')
args.add_argument('--jobs', type=int, default=2)
opts = args.parse_args()
here = Path(__file__).resolve().parent
parent = here.parent/'packaging-observation-concision'
record = json.loads(gzip.decompress((parent/'independent/final-sources.json.gz').read_bytes()))
changes = json.loads((here/'edits.json').read_text())
out = opts.out.resolve()
out.mkdir(parents=True,exist_ok=False)
subprocess.run([sys.executable,parent/'build.py','--prepare-only','--repo',opts.repo.resolve(),
                '--out',out/'parent'],check=True)
sources = out/'parent/parent/source'
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def source(name):
    return sources/(name+'.lean')
for name,row in record.items():
    assert sha(source(name))==row['source'], name
subprocess.run(['patch','--batch','--fuzz=0','-p1','-i',here/'changes.patch'],cwd=sources,check=True)
for name,edit in changes.items():
    assert sha(source(name))==edit['after'] and record[name]['source']==edit['before'], name
for name, row in record.items():
    imports = set(re.findall(r'^import (\w+)\s*$', source(name).read_text(), re.MULTILINE))
    assert imports & record.keys() == set(row['deps']), name
if opts.prepare_only:
    sys.exit()
if not opts.lake or not opts.mathlib:
    args.error('compilation needs --lake and --mathlib')
imports=out/'imports'
imports.mkdir()
logs=out/'logs'
logs.mkdir()
deps={name:set(row['deps']) for name,row in record.items()}
@cache
def cone(name):
    return {name}.union(*(cone(k) for k in deps[name]))
def compile(name):
    dest=imports/(name+'.olean')
    if opts.parent_imports and not (cone(name)&changes.keys()):
        prior=(opts.parent_imports/dest.name).resolve()
        assert sha(prior)==record[name]['artifact'], name
        dest.symlink_to(prior)
    else:
        with (logs/(name+'.log')).open('w') as log:
            subprocess.run([opts.lake.resolve(),'env','lean','-DwarningAsError=true','-DmaxHeartbeats=200000',
                            '-R',sources,'-o',dest,source(name)],cwd=opts.mathlib.resolve(),
                           env=dict(os.environ,LEAN_PATH=str(imports)),stdout=log,stderr=subprocess.STDOUT,check=True)
    return {'source':sha(source(name)),'artifact':sha(dest),'parents':sorted(deps[name]),'shared':dest.is_symlink()}
graph=TopologicalSorter(deps)
graph.prepare()
built={}
with ThreadPoolExecutor(opts.jobs) as pool:
    active={}
    while graph.is_active():
        for n in graph.get_ready():
            active[pool.submit(compile,n)]=n
        for job in wait(active,return_when=FIRST_COMPLETED)[0]:
            n=active.pop(job)
            built[n]=job.result()
            graph.done(n)
for name,src in [(n,parent) for n in ('PageConsumerEq','RemovalConsumerEq','PlacementConsumerEq','SequenceSourceEq')]+[('SourceElectionEq',here)]:
    subprocess.run([opts.lake.resolve(),'env','lean','-DwarningAsError=true','-R',src,'-o',imports/(name+'.olean'),
                    src/(name+'.lean')],cwd=opts.mathlib.resolve(),env=dict(os.environ,LEAN_PATH=str(imports)),check=True)
(out/'compiled.json.gz').write_bytes(gzip.compress(json.dumps(built,sort_keys=True).encode(),mtime=0))
