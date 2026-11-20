"""Independently recompute module identities and counts from the published compiler catalogue."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
from graphlib import TopologicalSorter

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--imports', type=Path, help='optional verified flat compiled directory from the parent replay')
ap.add_argument('--sdk', type=Path, help='also replay the seven targeted kernel roots using --imports')
args = ap.parse_args()
here = Path(__file__).resolve().parent
def read(p):
    with gzip.open(p) as f:
        return json.load(f)
catalogue = read(here.parent/'verification/sources.json.gz')
identity = read(here/'identities.json.gz')
graph = {n: sorted(r['direct']) for n,r in catalogue.items()}
if set(identity) != set(graph):
    raise ValueError('identities do not cover the exact published graph')
def digest(data):
    return hashlib.sha256(data).hexdigest()
ancestors = {}
for n in TopologicalSorter(graph).static_order():
    r = catalogue[n]
    parents = {k:[catalogue[k]['artifactSha'], identity[k]['identity']] for k in graph[n]}
    key = digest(json.dumps([n,r['sourceSha'],parents],sort_keys=True).encode())
    if key != identity[n]['identity'] or identity[n]['mode'] != r['mode']:
        raise ValueError(f'{n} source or import identity differs')
    for k in graph[n]:
        if r['direct'][k] != catalogue[k]['facets']:
            raise ValueError(f'{n} imports different facets of {k}')
    ancestors[n] = set(graph[n]).union(*(ancestors[m] for m in graph[n]))
    if args.imports:
        for ext, h in r['facets'].items():
            p = (args.imports/Path(*n.split('.'))).with_suffix(ext)
            if digest(p.read_bytes()) != h:
                raise ValueError(f'{n} {ext} differs')
counts = json.loads((here/'audit.json').read_text())
if counts['verifiedDirect'] != sum(map(len,graph.values())) or counts['verifiedTransitive'] != sum(map(len,ancestors.values())):
    raise ValueError('compiler graph size changed')
formal = ancestors['D18FittingRun']|{'D18FittingRun'}
cost = sum(catalogue[n]['physical'] for n in formal)
if len(formal) != 225 or cost != 43229:
    raise ValueError('formal caller counts changed')
if args.sdk:
    if not args.imports:
        ap.error('--sdk requires --imports')
    binpath = str(args.sdk.resolve()/'bin')
    env = {**os.environ,'LEAN_PATH':str(args.imports.resolve()),'PATH':binpath + os.pathsep + os.environ['PATH']}
    for n in counts['fresh']:
        subprocess.run([binpath+'/leanchecker','--verbose',n],check=True,env=env)
print(f'{len(graph)} compiler records, {counts["verifiedDirect"]} direct and {counts["verifiedTransitive"]} transitive bindings, {len(formal)} modules and {cost} lines in the formal caller')
