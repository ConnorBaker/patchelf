"""Rebuild the bounded research reverse over the authenticated generalized f8 imports."""
from pathlib import Path
from hashlib import sha256
import argparse, gzip, json, os, subprocess, shutil

parser = argparse.ArgumentParser()
for name in ('sdk', 'parent-imports', 'parent-source', 'repo', 'out'):
    parser.add_argument('--' + name, required=True, type=Path)
parser.add_argument('--reuse-selected', type=Path, help='optional verified research artifacts for a bounded replay')
parser.add_argument('--fresh', action='append', default=[], help='recompile this module even when selected artifacts are supplied')
parser.add_argument('--fixtures', type=Path, help='directory containing the ten named inputs')
args = parser.parse_args()
packet = Path(__file__).resolve().parent
ledger = json.loads(gzip.decompress((packet / 'sources-all.json.gz').read_bytes()))
reverse = set(json.loads((packet / 'result.json').read_text())['recompiled'])
reverse.update(['CoverageComparison', 'ShapeAPIs'])
stage = args.out.resolve()
stage.mkdir(exist_ok=False, parents=True)
src, lib = stage / 'src', stage / 'lib'
src.mkdir()
lib.mkdir()
env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(args.sdk.resolve() / 'bin') + ':' + os.environ['PATH'])
lean = str(args.sdk.resolve() / 'bin/lean')
def hashfile(path):
    return sha256(path.read_bytes()).hexdigest()
def check_facets(name, target):
    for ext, digest in ledger[name]['facets'].items():
        path = Path(str(target) + ext)
        assert hashfile(path) == digest, (name, ext)
done = set(ledger) - reverse
for name in sorted(done):
    rel = Path(*name.split('.'))
    target = args.parent_imports.resolve() / rel
    check_facets(name, target)
    (lib / rel).parent.mkdir(parents=True, exist_ok=True)
    for ext in ledger[name]['facets']:
        Path(str(lib / rel) + ext).symlink_to(str(target) + ext)
old = 'research/production-cli-parity/path-version-needs/fitting-source-choice/mode-source/original-validity/source/'
for name in sorted(reverse):
    choices = [packet / 'source' / (name + '.lean'), packet / 'audit' / (name + '.lean'), args.parent_source / (name + '.lean')]
    content = next((f.read_bytes() for f in choices if f.exists() and hashfile(f) == ledger[name]['sourceSha']), None)
    if content is None:
        content = subprocess.check_output(['git', '-C', args.repo, 'show', 'e06e12c0:' + old + name + '.lean'])
    dest = src / (name + '.lean')
    dest.write_bytes(content)
    assert hashfile(dest) == ledger[name]['sourceSha'], name
while reverse - done:
    group = sorted(n for n in reverse - done if set(ledger[n]['direct']) <= done)
    assert group, sorted(reverse - done)
    for name in group:
        f = src / (name + '.lean')
        dep_paths = subprocess.check_output([lean, '--deps', str(f)], cwd=src, env=env, text=True).splitlines()
        direct = set()
        for dep in map(Path, dep_paths):
            if dep.is_relative_to(lib):
                direct.add('.'.join(dep.relative_to(lib).with_suffix('').parts))
            else:
                key = str(dep.relative_to(args.sdk.resolve()))
                assert hashfile(dep) == ledger[name]['sdk'][key]
        assert direct == set(ledger[name]['direct']), name
        reuse = args.reuse_selected and name not in args.fresh
        if reuse:
            target = args.reuse_selected.resolve() / name
            check_facets(name, target)
            for ext in ledger[name]['facets']:
                shutil.copyfile(str(target) + ext, str(lib / name) + ext)
        else:
            subprocess.run([lean, '-j1', '-DwarningAsError=true', '--root=' + str(src), '-o', lib / (name + '.olean'), f], check=True, cwd=src, env=env)
        check_facets(name, lib / name)
        done.add(name)
for name in ['ModePublication','RawMode','FileCommand','CoverageComparison','ShapeAPIs']:
    subprocess.run(['leanchecker',name],check=True,cwd=src,env=env)
if args.fixtures:
    cases = json.loads((packet / 'controls.json').read_bytes())['cases']
    out = stage / 'outputs'
    out.mkdir()
    files = [args.fixtures.resolve() / c['name'] for c in cases]
    assert all(hashfile(f) == c['sourceSha'] for f,c in zip(files,cases))
    subprocess.run([lean,'--run',src / 'PublishedCases.lean',out,*files],cwd=src,env=env,check=True)
    for c in cases:
        product = out / c['name']
        assert product.exists() == c['selected'], c
        if product.exists():
            assert hashfile(product) == c['outputSha'], c
