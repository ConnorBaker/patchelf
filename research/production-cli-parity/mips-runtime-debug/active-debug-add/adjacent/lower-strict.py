"""Materialize the complete product import cone from its two Git inputs."""
import argparse, gzip, hashlib, json, os, subprocess as sp
from pathlib import Path

ap = argparse.ArgumentParser()
for key in ('repo', 'cli_repo', 'sdk', 'destination'):
    ap.add_argument(key, type=Path)
ap.add_argument('--sources-only', action='store_true')
a = ap.parse_args()
repo, cli, sdk, dest = (p.resolve() for p in (a.repo, a.cli_repo, a.sdk, a.destination))
dest.mkdir(parents=True, exist_ok=False)
rev = '35d369e22877e6c61dda5a81c084cc1c35c75ad2'
def show(r, key):
    return sp.check_output(['git', '-C', r, 'show', key])
cli_rev = json.loads(show(repo, rev + ':lean/lake-manifest.json'))['packages'][0]['rev']
reg = json.load(gzip.open(Path(__file__).with_name('product.json.gz')))
src, lib = dest / 'lean', dest / 'lib'
lib.mkdir()
(dest / 'version').write_bytes(show(repo, rev + ':version'))
for n, row in reg.items():
    f = Path(*n.split('.')).with_suffix('.lean')
    b = show(cli, cli_rev + ':' + str(f)) if n.startswith('Cli.') else show(repo, rev + ':lean/' + str(f))
    assert hashlib.sha256(b).hexdigest() == row['source'], n
    (src / f).parent.mkdir(parents=True, exist_ok=True)
    (src / f).write_bytes(b)
env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(sdk/'bin') + ':' + os.environ['PATH'])
done = set()
while len(done) < len(reg):
    ns = sorted(n for n in reg.keys() - done if reg[n]['imports'].keys() <= done)
    assert ns
    for n in ns:
        f = Path(*n.split('.'))
        if not a.sources_only:
            out = (lib / f).with_suffix('.olean')
            out.parent.mkdir(parents=True, exist_ok=True)
            sp.run(['lean', '-DwarningAsError=true', '--root', src, '-o', out, (src/f).with_suffix('.lean')], env=env, check=True)
            assert hashlib.sha256(out.read_bytes()).hexdigest() == reg[n]['olean'], n
        done.add(n)
print(f"{len(done)} modules; sources-only={a.sources_only}")
