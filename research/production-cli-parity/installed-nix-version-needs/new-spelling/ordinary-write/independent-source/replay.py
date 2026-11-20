"""Resolve pinned sources, reproduce the compiler graph and check or rebuild research artifacts."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

ap = ArgumentParser(description=__doc__)
ap.add_argument('--repo', type=Path, required=True, help='patchelf Git object database with the recorded research commits')
ap.add_argument('--cli', type=Path, required=True, help='the lean4-cli Git object database')
ap.add_argument('--sdk', type=Path, required=True, help='Lean 4.29.1 SDK root')
ap.add_argument('--lib', type=Path, required=True, help='verified flat compiler library, or production .lake/build/lib/lean with --build')
ap.add_argument('--cli-lib', type=Path, help='separate compiled Cli package if using --build')
ap.add_argument('--out', type=Path, required=True, help='new directory')
ap.add_argument('--build', action='store_true', help='compile all research modules from the sources; otherwise use --lib')
ap.add_argument('--kernel', action='store_true', help='replay all selected research modules with leanchecker')
args = ap.parse_args()
here = Path(__file__).parent
sdk = args.sdk.resolve()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
src = out / 'source'
lib = out / 'lib'
def read(name):
    with gzip.open(here / name) as f:
        return json.load(f)
roster = read('sources.json.gz')
fallback = read('fallback.json.gz')
sdk_hashes = read('bindings.json.gz')['sdkDirect']
def digest(data):
    return hashlib.sha256(data).hexdigest()
def require(ok, message):
    if not ok:
        raise ValueError(message)
def rel(name):
    return Path(*name.split('.'))
def verify(path, value):
    require(digest(path.read_bytes()) == value, f'wrong bytes: {path}')
def source(n):
    r = roster[n]
    a = r['authority']
    if 'embedded' in a:
        raw = fallback[n].encode()
    else:
        repo = args.cli if a.get('repository') == 'Cli' else args.repo
        raw = subprocess.check_output(['git', '-C', repo, 'show', a['commit'] + ':' + a['path']])
    require(digest(raw) == r['sourceSha'], f'wrong source: {n}')
    require(len(raw.splitlines()) == r['physical'] and sum(bool(l.strip()) for l in raw.splitlines()) == r['nonblank'], n)
    p = (src / rel(n)).with_suffix('.lean')
    p.parent.mkdir(exist_ok=True, parents=True)
    p.write_bytes(raw)
    if args.build and r['category'] == 'research':
        return
    origin = args.cli_lib if r['category'] == 'Cli' and args.cli_lib else args.lib
    for facet, sha in r['facets'].items():
        f = (origin / rel(n)).with_suffix(facet).resolve()
        verify(f, sha)
        dest = (lib / rel(n)).with_suffix(facet)
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.symlink_to(f)
with ThreadPoolExecutor(max_workers=4) as pool:
    list(pool.map(source, roster))
for n, h in sdk_hashes.items():
    verify((sdk / 'lib/lean' / rel(n)).with_suffix('.olean'), h)
env = {**os.environ, 'LEAN_PATH': str(lib), 'PATH': str(sdk / 'bin') + os.pathsep + os.environ['PATH']}
def run(cmd, **opts):
    return subprocess.run(cmd, cwd=src, env=env, check=True, text=True, **opts)
graph = {n: r['imports'] for n, r in roster.items()}
for n in TopologicalSorter(graph).static_order():
    r = roster[n]
    lean_file = rel(n).with_suffix('.lean')
    if args.build and r['category'] == 'research':
        artifact = (lib / rel(n)).with_suffix('.olean')
        artifact.parent.mkdir(parents=True, exist_ok=True)
        run([sdk/'bin/lean','-j1','-DwarningAsError=true','-o',artifact,lean_file], stdout=subprocess.DEVNULL)
        for facet, sha in r['facets'].items():
            verify((lib / rel(n)).with_suffix(facet), sha)
def imports(n):
    paths = run([sdk/'bin/lean','--deps',rel(n).with_suffix('.lean')], capture_output=True).stdout.splitlines()
    actual = set(map(Path, paths))
    r = roster[n]
    expected = {(lib / rel(m)).with_suffix('.olean') for m in r['imports']}
    expected.update((sdk / 'lib/lean' / rel(m)).with_suffix('.olean') for m in r['sdkImports'])
    require(actual == expected, f'import set changed for {n}: {actual ^ expected}')
with ThreadPoolExecutor(max_workers=4) as pool:
    list(pool.map(imports, roster))
def check(n):
    run([sdk/'bin/leanchecker','--verbose',n], stdout=subprocess.DEVNULL)
if args.kernel:
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(check, (n for n,r in roster.items() if r['category'] == 'research')))
closure = set()
todo = ['FittingQualifiedRun']
while todo:
    n = todo.pop()
    if n not in closure:
        closure.add(n)
        todo.extend(graph[n])
require(closure == set(roster), 'roster is not exactly the public root')
print(f'{len(closure)} source modules, {sum(map(len,graph.values()))} direct project and Cli imports; hashes, counts and SDK frontier matched')
