"""Recover the source text for the existing executable proof clients from their frozen packets."""
import gzip
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
CUTS = HERE.parents[1]
FORCE = CUTS / 'public-force'
PREPARED = CUTS / 'from-original/prepared'
WINNER = PREPARED.parent / 'registered-winner'
REVISION = 'd11194a45377c8ad22f607ec3401e7c16eb21619'
def read(file):
    return json.loads(gzip.decompress(file.read_bytes()))
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
def patch(stage, file):
    subprocess.run(['patch', '--quiet', '-p0', '-i', file], cwd=stage, check=True)

def materialize(work, native, lower):
    force = runpy.run_path(str(FORCE / 'replay.py'))
    graphs = read(FORCE / 'bindings.json.gz')
    previous = read(force['PREV'] / 'bindings.json.gz')
    for view in ['actual', 'covered']:
        stage, state = work / view, work / ('work-' + view)
        stage.mkdir()
        state.mkdir()
        original = {k:v for k,v in previous[view].items() if k in graphs[view] and k not in lower}
        force['prior']['restore'](state, stage, view, original, lower, native)
        if view == 'actual':
            patch(stage, FORCE / 'validator.patch')
    proof = work / 'unforced'
    base = PREPARED.parent
    runpy.run_path(str(base / 'finish/materialize.py'))['materialize'](proof)
    patch(proof, PREPARED / 'moved-caller.patch')
    patch(proof, WINNER / 'reuse-valid.patch')
    shutil.copyfile(PREPARED / 'ActualRoles.lean', proof / 'ActualRoles.lean')
    patch(proof, PREPARED / 'role-names/actual-roles.patch')
    graphs['unforced'] = read(WINNER / 'bindings.json.gz')['modules']
    for k, v in graphs['unforced'].items():
        if k in lower or k.startswith('Patchelf.'):
            continue
        name = k + '.lean'
        candidates = [f / name for f in (proof, WINNER, PREPARED, base, base/'typed', base/'finish', PREPARED/'role-names',
                                         CUTS/'unforced-public', CUTS/'cut-read')]
        src = next(f for f in candidates if f.is_file() and sha(f) == v['source'])
        if src != proof/name:
            shutil.copyfile(src, proof/name)
    for view, graph in graphs.items():
        stage = work / view
        for n, v in graph.items():
            if n in lower:
                continue
            f = Path(*n.split('.')).with_suffix('.lean')
            if n.startswith('Patchelf.'):
                src = native / f
                if not src.exists():
                    src.parent.mkdir(parents=True, exist_ok=True)
                    src.write_bytes(subprocess.check_output(['git','-C',HERE,'show',REVISION+':lean/'+f.as_posix()]))
            else:
                src = stage / f
            assert sha(src) == v.get('sourceSHA', v.get('source')), (view,n)
        for name in ('Patchelf','Cli'):
            if (stage/name).is_dir():
                shutil.rmtree(stage/name)
    patch(proof,HERE/'unforced.patch')
    shutil.copyfile(work/'actual/MovedCaller.lean',proof/'MovedCaller.lean')
    for n in ('StorageLaw','DefaultStorage'):
        shutil.copyfile(HERE.parent/(n+'.lean'),proof/(n+'.lean'))
    return graphs
