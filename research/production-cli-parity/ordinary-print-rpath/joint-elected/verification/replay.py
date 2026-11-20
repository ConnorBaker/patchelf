"""Replay the source-qualified public proof on an existing, verified native product."""
import argparse
import concurrent.futures
import functools
import gzip
import hashlib
import json
import os
import shutil
import subprocess
from collections import defaultdict
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
for key in ('sdk', 'baseline', 'parent-stage', 'expected', 'out'):
    p.add_argument('--' + key, type=lambda x: Path(x).resolve(), required=True)
p.add_argument('--sources', type=Path, action='append', required=True)
a = p.parse_args()
def catalogue(f):
    return json.loads(gzip.decompress(f.read_bytes()))['nodes']
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
old = catalogue(a.baseline)
new = catalogue(a.expected)
src, lib = a.out / 'src', a.out / 'olean'
a.out.mkdir(exist_ok=False, parents=True)
src.mkdir()
lib.mkdir()
candidates = defaultdict(list)
for root in a.sources:
    for f in root.rglob('*.lean'):
        candidates[f.name].append(f)
for m, node in new.items():
    if node['owner'] == 'research':
        path = src / (m + '.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        known = [a.parent_stage/'src'/(m+'.lean'), *candidates[path.name]]
        f = next((f for f in known if f.is_file() and sha(f)==node['source']), None)
        if f is None: raise ValueError(f'missing exact source for {m}')
        shutil.copyfile(f, path)
@functools.cache
def ancestors(m):
    return {m}.union(*(ancestors(d) for d in new[m]['imports']))
def unchanged(m):
    return all(t in old and all(new[t][k]==old[t][k] for k in ('source','imports','facets','owner'))
               for t in ancestors(m))
pending = set()
for m, node in new.items():
    if unchanged(m):
        (lib/m).parent.mkdir(parents=True, exist_ok=True)
        for suffix, digest in node['facets'].items():
            f=a.parent_stage/'olean'/(m+suffix)
            assert sha(f)==digest,(m,suffix)
            shutil.copyfile(f,lib/(m+suffix))
    else:
        assert node['owner']=='research',m
        pending.add(m)
env=os.environ|{'LEAN_PATH':str(lib)}
def compile(m):
    f=src/(m+'.lean')
    output=lib/(m+'.olean')
    output.parent.mkdir(parents=True,exist_ok=True)
    direct=subprocess.check_output([a.sdk/'bin/lean','--deps',f],env=env,text=True).splitlines()
    own=[str(Path(x).relative_to(lib).with_suffix('')) for x in direct if not Path(x).is_relative_to(a.sdk)]
    assert own==new[m]['imports'],(m,own,new[m]['imports'])
    for d in ancestors(m)-{m}:
        assert all(sha(lib/(d+s))==h for s,h in new[d]['facets'].items()),(m,d)
    subprocess.run([a.sdk/'bin/lean','-j1','-DwarningAsError=true','-DmaxHeartbeats=200000',
                    '-o',output,f],cwd=src,env=env,check=True)
    assert sha(output)==new[m]['facets']['.olean'],m
    print('verified',m,flush=True)
while pending:
    ready=sorted(m for m in pending if not set(new[m]['imports'])&pending)
    assert ready,pending
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(compile,ready))
    pending-=set(ready)
