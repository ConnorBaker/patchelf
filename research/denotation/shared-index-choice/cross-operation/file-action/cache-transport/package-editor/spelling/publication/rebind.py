"""Compile both prior file theorems and the spelling proof against one built source checkout."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
I = runpy.run_path(str(HERE / 'inherited.py'))
G = I['G']


def prepare(product, stage):
    I['materialize'](stage)
    subprocess.run(['patch', '-s', '-p1', '-i', HERE / 'existing-proofs.patch'], cwd=stage, check=True)
    files = [HERE / f'{name}.lean' for name in ('OriginalSelection', 'StoredPriority', 'SpellingFile', 'SpellingFileSource')]
    files.extend(HERE.parent / 'source-proof' / f'{name}.lean' for name in ('Original', 'PoolWords', 'UsefulImage'))
    files.append(HERE.parent / 'request/SourceRequest.lean')
    for file in files:
        shutil.copyfile(file, stage / file.name)
    subprocess.run(['patch', '-s', '-p1', '-i', HERE / 'file-resources.patch'], cwd=stage, check=True)
    runpy.run_path(str(HERE.parent / 'roles/lower.py'))['materialize'](stage)
    for area in (product / '.lake/build/lib/lean', product / '.lake/packages/Cli/.lake/build/lib/lean'):
        for file in area.rglob('*'):
            if file.is_file() and ('.olean' in file.suffixes or file.suffix == '.ir'):
                target = stage / file.relative_to(area)
                target.parent.mkdir(exist_ok=True, parents=True)
                target.symlink_to(file)


def build(sdk, stage, roots):
    env = dict(os.environ, PATH=f"{sdk}:{os.environ['PATH']}", LEAN_PATH=str(stage))
    def dependencies(n):
        src = stage / G['path'](n)
        imports = re.findall(r'^(?:public )?import (?:all )?([\w.]+)', src.read_text(), re.M)
        return {m for m in imports if (stage / G['path'](m)).is_file()}
    pending, graph = set(roots), {}
    while pending:
        n = pending.pop()
        graph[n] = dependencies(n)
        pending.update(graph[n] - graph.keys())
    pending = set(graph)
    def compile_(n):
        file = G['path'](n)
        subprocess.run([sdk / 'lean', '-j1', '-DwarningAsError=true', '-DmaxHeartbeats=200000',
                        '-o', file.with_suffix('.olean'), file], cwd=stage, env=env, check=True)
    with ThreadPoolExecutor(4) as pool:
        while pending:
            ready = sorted(n for n in pending if pending.isdisjoint(graph[n]))
            assert ready
            list(pool.map(compile_, ready))
            pending.difference_update(ready)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ('sdk', 'product', 'stage'):
        p.add_argument(arg, type=Path)
    a = p.parse_args()
    sdk, product, stage = (t.resolve() for t in (a.sdk,a.product,a.stage))
    prepare(product, stage)
    build(sdk, stage, ('SourceFile', 'CachePublication', 'SpellingFileSource'))
