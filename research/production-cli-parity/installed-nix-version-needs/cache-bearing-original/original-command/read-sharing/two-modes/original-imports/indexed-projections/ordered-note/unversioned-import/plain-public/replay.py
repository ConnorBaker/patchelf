"""Rebuild the selected source-reverse against the exact verified parent artifacts."""
from argparse import ArgumentParser
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
import subprocess
import sys
import shutil

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def load(p):
    return json.loads(gzip.decompress(p.read_bytes()))

def find(dirs, rel, target):
    for directory in dirs:
        p = directory / rel
        if p.is_file() and digest(p) == target:
            return p
    raise ValueError(f"no verified {rel} matching {target}")

parser = ArgumentParser(__doc__)
parser.add_argument('--repo', type=Path, required=True)
parser.add_argument('--sdk', type=Path, required=True, help='SDK root containing bin/lean')
parser.add_argument('--parent', type=Path, required=True, help='7f3d3d88e9 joined.json.gz')
parser.add_argument('--source', type=Path, action='append', default=[])
parser.add_argument('--lib', type=Path, action='append', default=[])
parser.add_argument('--out', type=Path, required=True)
parser.add_argument('--jobs', type=int, default=3)
args = parser.parse_args()
here = Path(__file__).resolve().parent
graph = load(here/'results/bindings.json.gz')
parent = load(args.parent)
refs = json.loads((here/'references.json').read_text())
work = args.out.resolve()
sources,lib = work/'src',work/'lib'
work.mkdir(parents=True,exist_ok=True)
sources.mkdir()
lib.mkdir()
sdk = args.sdk.resolve()/'bin'
env = dict(os.environ,LEAN_PATH=str(lib),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
todo = set()
files = {}
for name,row in graph.items():
    rel = Path(*name.split('.')).with_suffix('.lean')
    obj = rel.with_suffix('.olean')
    src = sources/rel
    src.parent.mkdir(exist_ok=True,parents=True)
    (lib/obj).parent.mkdir(exist_ok=True,parents=True)
    if name in refs:
        r = refs[name]
        src.write_bytes(subprocess.check_output(['git','-C',args.repo,'show',r['commit']+':'+r['file']]))
    else:
        shutil.copyfile(find([here/'source'] + args.source,rel,row['source']), src)
    assert digest(src)==row['source'], name
    files[name]=src
    if name in parent and parent[name]['source']==row['source'] and parent[name]['olean']==row['olean'] and parent[name]['direct']==row['direct']:
        donor=find(args.lib,obj,row['olean'])
        for facet in [donor,donor.with_suffix('.ir'),Path(str(donor)+'.private'),Path(str(donor)+'.server')]:
            if facet.is_file():
                (lib/obj.parent/facet.name).symlink_to(facet.resolve())
    else:
        todo.add(name)

# Rebuild transitive importers even if a previous compiled artifact happens to match.
while True:
    extra={n for n,row in graph.items() if set(row['direct']) & todo} - todo
    if not extra: break
    for n in extra:
        obj = lib / Path(*n.split('.')).with_suffix('.olean')
        if obj.is_symlink(): obj.unlink()
    todo |= extra
print(f"{len(graph)} selected modules, {len(todo)} fresh",flush=True)
def compile_one(n):
    obj=lib/files[n].relative_to(sources).with_suffix('.olean')
    subprocess.run([sdk/'lean','-DwarningAsError=true','-R',sources,'-o',obj,files[n]],env=env,check=True,
                   stdout=sys.stderr)
    assert digest(obj)==graph[n]['olean'],f"fresh artifact {n} differs"

with ThreadPoolExecutor(args.jobs) as pool:
    while todo:
        ready=sorted(n for n in todo if not set(graph[n]['direct']) & todo)
        assert ready,'cyclic import graph'
        for _ in pool.map(compile_one,ready): pass
        todo-=set(ready)
def deps(n):
    actual=subprocess.check_output([sdk/'lean','--deps',files[n]],env=env,text=True).splitlines()
    seen={}
    for item in actual:
        obj=Path(item)
        if obj.is_relative_to(lib):
            name='.'.join(obj.relative_to(lib).with_suffix('').parts)
            seen[name]=digest(obj)
    assert seen==graph[n]['direct'],(n,seen,graph[n]['direct'])
with ThreadPoolExecutor(args.jobs) as pool:
    for _ in pool.map(deps,graph):pass
for n in ['CacheModeUseful','CacheModeWitness']:
    subprocess.run([sdk/'leanchecker',n],env=env,cwd=work,check=True)
print('fresh reverse, all compiler imports and two kernel roots verified')
