"""Rebuild the changed ordinary public consumer on the checked 3987617f research and f8 product libraries."""
from pathlib import Path
import argparse, concurrent.futures, hashlib, json, os, re, shutil, subprocess

p = argparse.ArgumentParser(description=__doc__)
for name in ('parent', 'cli', 'lean', 'work'):
    p.add_argument('--'+name, type=Path, required=True)
p.add_argument('fixtures', nargs='*', type=Path)
a = p.parse_args()
here = Path(__file__).resolve().parent
work = a.work.resolve()
work.mkdir(exist_ok=False)
sources, lib = work/'source', work/'lib'
lib.mkdir()
shutil.copytree(a.parent/'source', sources)
for name, digest in json.loads((here/'parent-source.json').read_text()).items():
    assert hashlib.sha256((sources/(name+'.lean')).read_bytes()).hexdigest() == digest, name
changed = set()
for f in (here/'source').glob('*.lean'):
    shutil.copyfile(f, sources/f.name)
    changed.add(f.stem)
for name in ('Already','Branches','Cache'):
    shutil.copyfile(here/(name+'.lean'),sources/(name+'.lean'))
    changed.add(name)
imports = {f.stem:set(re.findall(r'^(?:public )?import ([\w.]+)',f.read_text(),re.M)) for f in sources.glob('*.lean')}
def closure(initial,step):
    result=set(initial)
    while True:
        old=result.copy()
        result|=step(result)
        if result==old:return result
used=closure({'PublishedCases','Already','Branches','Cache'},lambda s:set.union(*(imports[n] for n in s)) & imports.keys())
affected=closure(used & changed,lambda s:{n for n in used if imports[n]&s})
environment=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[lib,a.parent.resolve()/'lib',a.cli.resolve()])))
def run(name):
    result=subprocess.run([a.lean.resolve(),'-j1','-DwarningAsError=true','-o',lib/(name+'.olean'),name+'.lean'],cwd=sources,env=environment,capture_output=True,text=True)
    (work/(name+'.log')).write_text(result.stdout+result.stderr)
    result.check_returncode()
done=set()
while done!=affected:
    group=sorted(n for n in affected-done if (imports[n]&affected)<=done)
    assert group
    with concurrent.futures.ThreadPoolExecutor(3) as workers:list(workers.map(run,group))
    done.update(group)
print('rebuilt',len(done),sorted(done),flush=True)
if a.fixtures:
    (work/'outputs').mkdir()
    subprocess.run([a.lean.resolve(),'-DwarningAsError=true','--run',sources/'PublishedCases.lean',work/'outputs',*(f.resolve() for f in a.fixtures)],env=environment,check=True)
