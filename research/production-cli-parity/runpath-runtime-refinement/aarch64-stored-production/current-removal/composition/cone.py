"""Report the transitive project sources the selected Lean compiler imports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser(__doc__)
for arg in ('lean','project','imports','proofs','out'):
    p.add_argument('--'+arg,required=True,type=Path)
p.add_argument('--cli',action='store_true',help='also audit the built complete production frontend')
a = p.parse_args()
lib = a.imports.resolve()
proof = a.proofs.resolve()
project = a.project.resolve()
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[proof,lib])))
nodes = {}

def node(key, path):
    if key in nodes:
        return
    lines = path.read_text().splitlines()
    deps = subprocess.check_output([str(a.lean.resolve()),'--deps',str(path)],env=env,text=True).splitlines()
    record = {'source':hashlib.sha256(path.read_bytes()).hexdigest(),'physical':len(lines),
              'nonblank':sum(bool(line.strip()) for line in lines),'imports':[]}
    nodes[key] = record
    for dep in map(Path,deps):
        if dep.is_relative_to(proof):
            name = str(dep.relative_to(proof).with_suffix('')).replace('/','.')
            src = dep.with_suffix('.lean')
        elif dep.is_relative_to(lib):
            rel = dep.relative_to(lib)
            name = str(rel.with_suffix('')).replace('/','.')
            src = project/rel.with_suffix('.lean')
        else:
            continue
        record['imports'].append(name)
        node(name,src)
        nodes[name]['olean'] = hashlib.sha256(dep.read_bytes()).hexdigest()

def walk(key):
    return {key}.union(*(walk(dep) for dep in nodes[key]['imports']))

from functools import cache
walk = cache(walk)
totals = {}
roots = [('SequenceMeaning',proof/'SequenceMeaning.lean'),('Witness',proof/'Witness.lean')]
if a.cli:
    roots.append(('Patchelf.Main',project/'Patchelf'/'Main.lean'))
for name, path in roots:
    node(name,path)
    scope = walk(name)
    totals[name] = {'files':len(scope), 'physical':sum(nodes[x]['physical'] for x in scope),
                    'nonblank':sum(nodes[x]['nonblank'] for x in scope)}
a.out.write_text(json.dumps({'totals':totals,'modules':nodes},sort_keys=True,indent=2)+'\n')
print(totals)
