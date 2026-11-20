"""Replay the complete changed-path proof against the supplied 5ca production build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

args = argparse.ArgumentParser()
for name in ('sdk', 'production', 'work'):
    args.add_argument('--' + name, required=True, type=Path)
for name in ('original-cli','ordinary-cli','original-lib','ordinary-lib'):
    args.add_argument('--' + name, type=Path)
a = args.parse_args()
here = Path(__file__).resolve().parent
work = a.work.resolve()
work.mkdir(parents=True, exist_ok=False)
lib, source = work/'imports', work/'source'
lib.mkdir()
source.mkdir()
prod = a.production.resolve()
cli = prod/'.lake/packages/Cli'
pins = json.loads((here/'sources.json').read_text())
for name, info in pins.items():
    path = Path(name.replace('.', '/')+'.lean')
    roots = {
        'production': [prod],
        'Cli': [cli],
        'research': [here/'source', here.parent/'ordinary055'/'source', here.parent/'055b', here.parent/'virtual/source'],
    }
    f = next(root/path for root in roots[info['owner']] if (root/path).is_file())
    assert hashlib.sha256(f.read_bytes()).hexdigest() == info['sha256'], name
    if info['owner'] == 'research':
        dest = source/path
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(f, dest)
for prebuilt in (prod/'.lake/build/lib/lean', cli/'.lake/build/lib/lean'):
    for f in prebuilt.rglob('*'):
        if not f.is_file(): continue
        rel = f.relative_to(prebuilt)
        name = str(rel).split('.')[0].replace('/','.')
        if pins.get(name,{}).get('owner') == 'research': continue
        dest = lib/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        if not dest.exists(): dest.symlink_to(f)
sdk = a.sdk.resolve()/'bin/lean'
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[lib,prod/'.lake/build/lib/lean',cli/'.lake/build/lib/lean'])))
def run(command):
    completed = subprocess.run([sdk, '-j1','-DwarningAsError=true', *command], cwd=source,
        env=env, text=True, stdout=subprocess.PIPE)
    assert completed.returncode == 0, completed.stdout
    assert 'sorryAx' not in completed.stdout
    return completed.stdout
built = set()
def build(name):
    if name in built or pins.get(name,{}).get('owner') != 'research':
        return
    f = Path(name.replace('.','/')+'.lean')
    for dep in re.findall(r'^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)',(source/f).read_text(),re.M):
        build(dep)
    target = (lib/f).with_suffix('.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    print(name,run(['-o',target,f]).rstrip(),flush=True)
    built.add(name)
build('PlaceFiles')
assert len(built) == sum(i['owner']=='research' for i in pins.values())
inputs = json.loads((here.parent/'e24/observations/inputs.json').read_text())
for label in ('cli','lib'):
    src,ordinary = getattr(a,'original_'+label),getattr(a,'ordinary_'+label)
    if src and ordinary:
        assert hashlib.sha256(src.read_bytes()).hexdigest() == inputs[label]['sha']
        print(run(['--run','PlaceFiles.lean',src.resolve(),ordinary.resolve(),inputs[label]['requests']['last-dir']['suffix']]),end='',flush=True)
