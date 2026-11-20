"""Check this source proof against a supplied 9e production build and Lean 4.29.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

p = argparse.ArgumentParser()
for key in ('sdk', 'product', 'work'):
    p.add_argument('--'+key, type=Path, required=True)
p.add_argument('--git', type=Path, default=Path.cwd(), help='patchelf repository containing the evidence commits')
p.add_argument('--case', nargs=3, action='append', default=[], metavar=('ORIGINAL', 'REQUEST_FILE', 'ORDINARY_OUTPUT'))
p.add_argument('--disjoint-first', action='store_true', help='select the proven equal disjoint-window fast path')
p.add_argument('--materialize-only', action='store_true', help='extract the complete verified standalone research sources')
a = p.parse_args()
here = Path(__file__).resolve().parent
work = a.work.resolve()
src = work/'source'
lib = work/'imports'
work.mkdir(parents=True, exist_ok=False)
src.mkdir()
lib.mkdir()
data = json.loads((here/'bindings.json').read_text())
prod = a.product.resolve()
cli = prod/'.lake/packages/Cli'
def digest(body):
    return hashlib.sha256(body).hexdigest()
for group, modules in data.items():
    for name, rec in modules.items():
        rel = Path(name.replace('.','/')+'.lean')
        if group == 'research':
            local = here/'source'/rel
            content = local.read_bytes() if local.is_file() else subprocess.check_output(
                ['git','cat-file','blob',rec['blob']],cwd=a.git)
            dest = src/rel
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(content)
        else:
            content = ((prod if group == 'production' else cli)/rel).read_bytes()
        if digest(content) != rec['sha256']:
            raise ValueError('source hash mismatch: '+name)
shutil.copyfile(here/'source/NormalFit.lean',src/'NormalFit.lean')
if a.disjoint_first:
    for f in ('Dirty.lean','DisjointProof.lean','Overlaps.lean'):
        shutil.copyfile(here/'disjoint-first'/f,src/f)
if a.materialize_only:
    raise SystemExit
for root in (prod/'.lake/build/lib/lean',cli/'.lake/build/lib/lean'):
    for f in root.rglob('*'):
        if not f.is_file(): continue
        rel = f.relative_to(root)
        if str(rel).split('.')[0].replace('/','.') in data['research']: continue
        dest = lib/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        if not dest.exists(): dest.symlink_to(f)
env = os.environ | {'LEAN_PATH':os.pathsep.join(map(str,[lib,prod/'.lake/build/lib/lean',cli/'.lake/build/lib/lean']))}
lean = str((a.sdk/'bin/lean').resolve())
def run(args):
    result = subprocess.run([lean,'-j1','-DwarningAsError=true',*args],cwd=src,env=env,text=True,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(result.stdout,end='',flush=True)
    if result.returncode or 'sorryAx' in result.stdout: raise RuntimeError(args)
built = set()
def compile_one(n):
    if n in built or n not in data['research']: return
    for dep in data['research'][n]['imports']: compile_one(dep)
    rel = Path(n.replace('.','/')+'.lean')
    target = lib/rel.with_suffix('.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    print('compile',n,flush=True)
    run(['-o',target,rel])
    built.add(n)
compile_one('FitPublic')
assert built == set(data['research'])
run(['NormalFit.lean'])
if a.disjoint_first:
    run(['-o',lib/'DisjointProof.olean','DisjointProof.lean'])
    run(['--run','Overlaps.lean'])
for case in a.case:
    run(['--run','NormalFit.lean',*[Path(f).resolve() for f in case]])
