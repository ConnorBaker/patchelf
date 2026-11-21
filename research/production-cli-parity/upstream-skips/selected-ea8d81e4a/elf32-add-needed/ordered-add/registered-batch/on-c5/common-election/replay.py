"""Check the one-module candidate, both kernel equalities and the real reader discriminators."""
import argparse, hashlib, io, json, os, pathlib, subprocess, tarfile, tempfile
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('sdk', type=pathlib.Path, help='Lean 4.29.1 bin directory')
p.add_argument('lower', type=pathlib.Path, help='source-bound a75dad61c flat product prefix')
args = p.parse_args()
sdk, lower = args.sdk.resolve(), args.lower.resolve()
here = pathlib.Path(__file__).resolve().parent
manifest = json.loads((here/'bindings.json').read_text())
sha = lambda data: hashlib.sha256(data).hexdigest()
rel = pathlib.Path('Patchelf/Elf/OrderedAdd.lean')
git = lambda pin: subprocess.check_output(['git', '-C', here, 'show', pin+':lean/'+str(rel)])
for module, digest in manifest['direct'].items():
    assert sha((lower/pathlib.Path(*module.split('.')).with_suffix('.olean')).read_bytes()) == digest, module
src = git(manifest['candidate'])
assert sha(src) == manifest['source']
parent = git(manifest['parent']).decode()
compat = (here/'Compat.lean').read_text()
for name, end, old in [('sourceAnchor', 'def Anchor.check', 'oldAnchor'), ('dependencyCursor', 'def DependencyMeaning', 'oldCursor')]:
    definition = parent.split('def '+name+' ',1)[1].split(end,1)[0]
    assert ('private def '+old+' '+definition) in compat, name
with tempfile.TemporaryDirectory(prefix='shared-election-') as tmp:
    w = pathlib.Path(tmp)
    root = w/'work'
    path = root/rel
    path.parent.mkdir(parents=True)
    path.write_bytes(src)
    for dir in [pathlib.Path('Patchelf'), rel.parent]:
        for x in (lower/dir).iterdir():
            y = root/dir/x.name
            if not y.exists() and not x.name.startswith('OrderedAdd.'):
                y.symlink_to(x)
    env = dict(os.environ, PATH=f'{sdk}:{os.environ["PATH"]}', LEAN_PATH=f'{root}:{lower}')
    def run(argv, cwd):
        return subprocess.check_output(argv, cwd=cwd, env=env)
    run([sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel], root)
    for ext, digest in manifest['facets'].items():
        assert sha(path.with_suffix(ext).read_bytes()) == digest, ext
    (w/'Compat.lean').write_text(compat)
    run([sdk/'lean','-DwarningAsError=true','-o','Compat.olean','Compat.lean'],w)
    assert sha((w/'Compat.olean').read_bytes()) == manifest['compare']
    env['LEAN_PATH'] = f'{w}:{root}:{lower}'
    run([sdk/'leanchecker','Compat'], w)
    cases = ['short','empty','invalid','different']
    with tarfile.open(here/'readings.tar.gz') as archive:
        for name in cases:
            data = archive.extractfile(name).read()
            assert sha(data) == manifest['inputs'][name]
            (w/name).write_bytes(data)
    assert run([sdk/'lean','--run',here/'Difference.lean',*cases],w) == (here/'difference.log').read_bytes()
    print('PASS. Both exact predecessor elections are definitionally equal on every input; 12 scoped reader comparisons match.')
