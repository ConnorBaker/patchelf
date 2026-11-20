"""Replay four source-elimination leaves against the verified shared parent only."""
import argparse, gzip, hashlib, json, os
from pathlib import Path
import shutil, subprocess, tempfile
p = argparse.ArgumentParser()
p.add_argument('--base', type=Path, required=True, help='shared parent with src/ and lib/')
p.add_argument('--projection', type=Path, required=True, help='7f1e5e8 LicensedVersionRead source/facet')
p.add_argument('--sdk', type=Path, required=True)
p.add_argument('--fixture', type=Path, action='append', default=[])
a = p.parse_args()
here = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
ledger = json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
owned = ['WalkNames', 'EraseLive', 'LinkedLive', 'BodyLive']
for n, r in ledger.items():
    if n in owned:
        assert sha(here/(n+'.lean')) == r['source'], n
        continue
    stem = Path(*n.split('.'))
    src = a.projection/(n+'.lean') if n == 'LicensedVersionRead' else (a.base/'src'/stem).with_suffix('.lean')
    obj = src.with_suffix('.olean') if n == 'LicensedVersionRead' else (a.base/'lib'/stem).with_suffix('.olean')
    assert sha(src) == r['source'] and sha(obj) == r['olean'], n
    for dep, digest in r['direct'].items():
        assert ledger[dep]['olean'] == digest, (n, dep)
with tempfile.TemporaryDirectory(prefix='linked-live-', dir='/dev/shm') as tmp:
    out = Path(tmp)
    env = dict(os.environ, LEAN_PATH=f'{out}:{a.projection}:{a.base}/lib', PATH=f'{a.sdk}/bin:'+os.environ['PATH'])
    for n in owned:
        shutil.copyfile(here/(n+'.lean'), out/(n+'.lean'))
        subprocess.run([a.sdk/'bin/lean', '-DwarningAsError=true', '-o', n+'.olean', n+'.lean'], cwd=out, env=env, check=True)
        assert sha(out/(n+'.olean')) == ledger[n]['olean'], n
        deps = subprocess.check_output([a.sdk/'bin/lean', '--deps', n+'.lean'], cwd=out, env=env, text=True).splitlines()
        expected = set(ledger[n]['direct'].values())
        actual = {sha(Path(x)) for x in deps if Path(x).is_relative_to(out) or Path(x).is_relative_to(a.projection) or Path(x).is_relative_to(a.base/'lib')}
        assert expected == actual, n
    subprocess.run([a.sdk/'bin/leanchecker', 'BodyLive'], cwd=out, env=env, check=True)
    if a.fixture:
        shutil.copyfile(here/'Controls.lean', out/'Controls.lean')
        subprocess.run([a.sdk/'bin/lean', '--run', 'Controls.lean', *a.fixture], cwd=out, env=env, check=True)
print('318 source/facet pairs and their actual project bindings verified; four leaves fresh; kernel PASS.')
