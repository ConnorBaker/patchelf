"""Materialize the complete product import cone from its two Git inputs."""
from concurrent.futures import ThreadPoolExecutor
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
selected = {}
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def build(n):
    f = Path(*n.split('.'))
    inp = (src/f).with_suffix('.lean')
    out = (lib/f).with_suffix('.olean')
    out.parent.mkdir(parents=True, exist_ok=True)
    deps = sp.check_output(['lean','--deps',inp],env=env,text=True).splitlines()
    project = {}
    for name in deps:
        dep = Path(name).resolve()
        if dep.is_relative_to(lib):
            key = '.'.join(dep.relative_to(lib).with_suffix('').parts)
            project[key] = digest(dep)
            assert selected[key]['olean'] == project[key]
        else:
            assert dep.is_relative_to(sdk / 'lib/lean'), dep
    assert project.keys() == reg[n]['imports'].keys(), n
    sp.run(['lean', '-DwarningAsError=true', '--root', src, '-o', out, inp], env=env, check=True)
    return n, dict(source=digest(inp),olean=digest(out),ir=digest(out.with_suffix('.ir')),imports=project)
with ThreadPoolExecutor(max_workers=5) as pool:
    while len(selected) < len(reg):
        ns = sorted(n for n in reg.keys() - selected.keys() if reg[n]['imports'].keys() <= selected.keys())
        assert ns
        if a.sources_only:
            selected.update({n: {} for n in ns})
        else:
            selected.update(pool.map(build,ns))
            print('compiled',len(selected),'of',len(reg),flush=True)
if not a.sources_only:
    (dest/'fresh-product.json.gz').write_bytes(gzip.compress(json.dumps(selected,sort_keys=True).encode(),mtime=0))
    differences = [n for n in reg if selected[n]['olean'] != reg[n]['olean']]
    print('historical differing facets:',len(differences),differences)
print(f"{len(selected)} modules; sources-only={a.sources_only}")
