"""Recreate the 912 package law's product imports and their original package identities."""
import hashlib
import json
import subprocess as sp
from pathlib import Path

PRODUCT = '912e9c71f720acba80fd6ded84fa51b76ca7d18b'
EQUIVALENT = '229ce62493e2b4638b0670f1266f0995c06cb4e7'
PACKAGED = {'Basic','InterpSection','Layout','PathBytes','Reader','Splice','Writer'}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def require(actual, expected, label):
    if actual != expected:
        raise ValueError(f'{label}: expected {expected!r}, got {actual!r}')

def product(repo, sdk, lower, expected, build, env):
    pin = PRODUCT
    if build:
        if sp.run(['git','-C',repo,'cat-file','-e',pin+'^{commit}'],stderr=sp.DEVNULL).returncode:
            pin = EQUIVALENT
        lower.mkdir()
    seen = set()
    def visit(name):
        if name in seen:
            return
        record = expected[name]
        for dep in record['deps']:
            visit(dep)
        rel = Path(*name.split('.')).with_suffix('.lean')
        src = lower / rel
        if build:
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(sp.check_output(['git','-C',repo,'show',f'{pin}:lean/{rel}']))
        require(digest(src),record['source'],name+' source')
        if build:
            command = [sdk/'lean','-DwarningAsError=true']
            if rel.stem in PACKAGED:
                setup = dict(name=name,package='patchelf',isModule=True,importArts={},
                             dynlibs=[],plugins=[],options={})
                (lower/'setup.json').write_text(json.dumps(setup))
                command += ['--setup','setup.json']
            sp.run(command+['-o',rel.with_suffix('.olean'),rel],cwd=lower,env=env,check=True)
        require(digest(src.with_suffix('.olean')),record['olean'],name+' interface')
        seen.add(name)
    for name in expected:
        if name.startswith('Patchelf.'):
            visit(name)
    require(len(seen),17,'product closure')
