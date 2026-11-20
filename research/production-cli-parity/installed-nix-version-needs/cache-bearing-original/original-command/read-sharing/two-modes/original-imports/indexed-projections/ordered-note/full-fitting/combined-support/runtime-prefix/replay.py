"""Recheck the narrow source runtime-body crossing on a coherent shared parent."""
import argparse, gzip, hashlib, json, os
from pathlib import Path
import shutil, subprocess, tempfile
p = argparse.ArgumentParser()
p.add_argument('--base', type=Path, required=True, help='verified shared parent src/ and lib/')
p.add_argument('--extras', type=Path, required=True, help='existing combined-support SplitBodyBytes source/facet')
p.add_argument('--sdk', type=Path, required=True)
p.add_argument('--fixture', type=Path, action='append', default=[])
a = p.parse_args()
here = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
ledger = json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
owned = ['RuntimePrefix', 'RuntimeWindow', 'RuntimeRolePrefix', 'RuntimeBody', 'RuntimeCases']
for n, row in ledger.items():
    if n in owned:
        assert sha(here/(n+'.lean')) == row['source'], n
        continue
    stem = Path(*n.split('.'))
    src = a.extras/(n+'.lean') if n == 'SplitBodyBytes' else (a.base/'src'/stem).with_suffix('.lean')
    obj = src.with_suffix('.olean') if n == 'SplitBodyBytes' else (a.base/'lib'/stem).with_suffix('.olean')
    assert sha(src) == row['source'] and sha(obj) == row['olean'], n
    for dep, digest in row['direct'].items(): assert ledger[dep]['olean'] == digest, (n,dep)
with tempfile.TemporaryDirectory(prefix='runtime-prefix-', dir='/dev/shm') as tmp:
    out = Path(tmp)
    env = dict(os.environ, LEAN_PATH=f'{out}:{a.extras}:{a.base}/lib', PATH=f'{a.sdk}/bin:'+os.environ['PATH'])
    for n in owned:
        shutil.copyfile(here/(n+'.lean'), out/(n+'.lean'))
        subprocess.run([a.sdk/'bin/lean', '-DwarningAsError=true', '-o', n+'.olean', n+'.lean'], cwd=out, env=env, check=True)
        assert sha(out/(n+'.olean')) == ledger[n]['olean'], n
        deps = subprocess.check_output([a.sdk/'bin/lean', '--deps', n+'.lean'], cwd=out, env=env, text=True).splitlines()
        actual = {sha(Path(x)) for x in deps if Path(x).is_relative_to(out) or Path(x).is_relative_to(a.extras) or Path(x).is_relative_to(a.base/'lib')}
        assert actual == set(ledger[n]['direct'].values()), n
    for n in ['RuntimeCases', 'RuntimeBody']:
        subprocess.run([a.sdk/'bin/leanchecker', n], cwd=out, env=env, check=True)
    subprocess.run([a.sdk/'bin/lean', '--run', 'RuntimeCases.lean', *a.fixture], cwd=out, env=env, check=True)
print('All 65 source/facet pairs and bindings checked; five small leaves fresh; kernels PASS.')
