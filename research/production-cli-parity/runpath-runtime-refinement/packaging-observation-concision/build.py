"""Reconstruct the bounded GNU command, apply the selected changes, and verify compiler inputs."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import cache
from graphlib import TopologicalSorter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

parser = argparse.ArgumentParser(description=__doc__)
for option in ('repo', 'out', 'lake', 'mathlib', 'parent-imports'):
    parser.add_argument('--'+option, type=Path, required=option in ('repo','out'))
parser.add_argument('--prepare-only', action='store_true')
parser.add_argument('--jobs', type=int, default=2)
args = parser.parse_args()
here = Path(__file__).resolve().parent
parent = here.parent/'bounded-gnu-packaging'
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
subprocess.run([sys.executable, parent/'build.py', '--normal', '--prepare-only',
                '--repo', args.repo.resolve(), '--out', out/'parent'], check=True)
source = out/'parent/source'
original = json.loads(gzip.decompress((parent/'normal-sources.json.gz').read_bytes()))
changes = json.loads((here/'edits.json').read_text())
for name, entry in changes.items():
    prior = source/(name+'.lean')
    assert (digest(prior) if prior.exists() else None) == entry['before'], name
subprocess.run(['patch','--batch','--fuzz=0','-p1','-i',here/'changes.patch'], cwd=source, check=True)
for name, entry in changes.items():
    assert digest(source/(name+'.lean')) == entry['after'], name
if args.prepare_only:
    sys.exit()
if not args.lake or not args.mathlib:
    parser.error('compilation requires --lake and --mathlib')
paths = {p.stem:p for p in source.glob('*.lean')}
parents = {n:set(re.findall(r'^import (\w+)\s*$', p.read_text(), re.M)) & paths.keys() for n,p in paths.items()}
@cache
def cone(name):
    return {name}.union(*(cone(d) for d in parents[name]))
roots = ('PackagingAppendMain','OptionalRoleReadMain','UsefulExistingPath','ProjectedObservation','SimultaneousNeeded')
all_names = set().union(*(cone(n) for n in roots))
imports = out/'imports'
imports.mkdir()
logs = out/'records'
logs.mkdir()
env = dict(os.environ, LEAN_PATH=str(imports))
def build(name):
    artifact = imports/(name+'.olean')
    cached = args.parent_imports/artifact.name if args.parent_imports else None
    if not (cone(name) & changes.keys()) and cached and cached.is_file() and digest(cached)==original[name]['artifact']:
        artifact.symlink_to(cached.resolve())
    else:
        with (logs/(name+'.log')).open('w') as log:
            subprocess.run([args.lake.resolve(),'env','lean','-DwarningAsError=true','-DmaxHeartbeats=200000',
                            '-R',source,'-o',artifact,paths[name]], cwd=args.mathlib.resolve(), env=env,
                           stdout=log,stderr=subprocess.STDOUT,check=True)
    return dict(source=digest(paths[name]),artifact=digest(artifact),shared=artifact.is_symlink(),
                direct={d:digest(imports/(d+'.olean')) for d in sorted(parents[name])})
graph = TopologicalSorter({n:parents[n] for n in all_names})
graph.prepare()
records = {}
with ThreadPoolExecutor(args.jobs) as workers:
    running = {}
    while graph.is_active():
        for name in graph.get_ready():
            running[workers.submit(build,name)] = name
        for task in wait(running,return_when=FIRST_COMPLETED)[0]:
            name = running.pop(task)
            records[name] = task.result()
            graph.done(name)
for name in ('PageConsumerEq','RemovalConsumerEq','PlacementConsumerEq','SequenceSourceEq'):
    subprocess.run([args.lake.resolve(),'env','lean','-DwarningAsError=true','-R',here,
                    '-o',imports/(name+'.olean'),here/(name+'.lean')],cwd=args.mathlib.resolve(),env=env,check=True)
(out/'compiled.json.gz').write_bytes(gzip.compress(json.dumps(records,sort_keys=True).encode(),mtime=0))
