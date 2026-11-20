"""Rebuild the two consumers against the d161 ledger in a disposable directory."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

p = argparse.ArgumentParser()
p.add_argument('repository', type=Path)
p.add_argument('sdk', type=Path)
p.add_argument('--baseline-lib', type=Path, help='optional verified d161 facets')
p.add_argument('--cases', action='store_true')
args = p.parse_args()
repo = args.repository.resolve()
sdk = args.sdk.resolve()
here = Path(__file__).resolve().parent
packet = repo / 'research/production-cli-parity/installed-nix-version-needs/cache-bearing-original'
published = packet / 'original-command/read-sharing/two-modes/original-imports'
with tempfile.TemporaryDirectory(prefix='elf-linked-projection-') as tmp:
    d = Path(tmp)
    src = d / 'src'
    lib = d / 'lib'
    for name in ['src', 'lib', 'log']:
        (d / name).mkdir()
    env = dict(os.environ, PROJECTION_LEAN_SDK=str(sdk), LEAN_PATH=str(lib), PATH=str(sdk/'bin')+':'+os.environ['PATH'])
    def run(*a, cwd=src):
        subprocess.run(a, cwd=cwd, env=env, check=True)
    for script in ['material.py','build.py','measure.py']:
        shutil.copyfile(here/script, d/script)
    run('python3',d/'material.py',repo)
    import gzip, hashlib
    def digest(f):
        return hashlib.sha256(f.read_bytes()).hexdigest()
    old = json.loads(gzip.decompress((published/'ledger.json.gz').read_bytes()))
    changed = {f.stem for f in (here/'src').glob('*.lean')}
    affected = set(changed)
    while more := {k for k,v in old.items() if affected.intersection(v['direct'])}-affected:
        affected |= more
    if args.baseline_lib:
        for k in old.keys()-affected:
            path = Path(*k.split('.')).with_suffix('.olean')
            original = args.baseline_lib.resolve()/path
            assert digest(original)==old[k]['olean'], k
            for facet in original.parent.glob(original.stem+'.*'):
                target=lib/path.parent/facet.name
                target.parent.mkdir(parents=True,exist_ok=True)
                os.symlink(facet,target)
    for name in changed:
        shutil.copy(here/'src'/(name+'.lean'),src)
    run('python3',d/'build.py',repo,'all')
    run('python3',d/'measure.py',d,published)
    result = json.loads(gzip.decompress((d/'new-ledger.json.gz').read_bytes()))
    expected = json.loads(gzip.decompress((here/'new-ledger.json.gz').read_bytes()))
    assert result == expected
    for name in ['CacheModeUseful','CacheModeWitness']:
        run('leanchecker',name)
    if args.cases:
        fixtures = json.loads((packet/'fixture-inputs/inputs.json').read_bytes())
        for case in json.loads((published/'public-cases.json').read_bytes()):
            key=case['case']; meta=fixtures[key]
            for field in ['request','cached']:
                f=d/(key+'-'+field)
                f.write_bytes(subprocess.check_output(['git','-C',repo,'cat-file','blob',meta[field+'Git']]))
                assert digest(f)==meta[field+'SHA256']
            out=d/(key+'-'+case['mode']+'.out')
            run('lean','--run',published/'SourceCases.lean',case['mode'],d/(key+'-cached'),d/(key+'-request'),out)
            assert digest(out)==case['output']
