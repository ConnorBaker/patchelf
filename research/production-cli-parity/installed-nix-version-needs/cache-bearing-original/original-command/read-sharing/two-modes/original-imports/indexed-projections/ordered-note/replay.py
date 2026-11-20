"""Verify selected source against the restored immutable section-total prefix, then check both kernels."""
import argparse, gzip, hashlib, io, json, os, subprocess, tarfile, tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for opt in ('repo', 'sdk', 'base'):
    parser.add_argument('--' + opt, type=Path, required=True)
args = parser.parse_args()
repo, sdk, base = (p.resolve() for p in (args.repo, args.sdk, args.base))
here = Path(__file__).resolve().parent
receipt = json.loads((here / 'receipt.json').read_text())
packet = 'research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command'
archive = packet + '/read-sharing/two-modes/original-imports/indexed-projections/section-total-evidence.tar.gz'
data = subprocess.check_output(['git', '-C', repo, 'show', receipt['parent'] + ':' + archive])
with tarfile.open(fileobj=io.BytesIO(data)) as t:
    parent = json.load(t.extractfile('section-total-source/bindings.json'))

def check(path, expected):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == expected, str(path)

def file(module, suffix):
    return Path(*module.split('.')).with_suffix(suffix)

old = json.loads(gzip.decompress((repo / packet / 'closure.json.gz').read_bytes()))
for mod, row in parent.items():
    check(base / 'src' / file(mod, '.lean'), row['source'])
    check(base / 'lib' / file(mod, '.olean'), row['olean'])
    for dep, digest in row['direct'].items():
        check(base / 'lib' / file(dep, '.olean'), digest)
    if mod in old:
        for f, digest in old[mod]['sdk'].items():
            check(sdk / f, digest)
        for ext, digest in old[mod]['facets'].items():
            if ext != '.olean' and row['source'] == old[mod]['sourceSha']:
                check(base / 'lib' / file(mod, ext), digest)
with tempfile.TemporaryDirectory(prefix='ordered-note-') as tmp:
    out = Path(tmp)
    env = dict(os.environ, LEAN_PATH=str(out) + ':' + str(base / 'lib'), PATH=str(sdk / 'bin') + ':' + os.environ['PATH'])
    for mod, row in receipt['leaves'].items():
        check(here / file(mod, '.lean'), row['source'])
        for dep, digest in row['direct'].items():
            root = out if dep in receipt['leaves'] else base / 'lib'
            check(root / file(dep, '.olean'), digest)
        subprocess.run([sdk / 'bin/lean', '-DwarningAsError=true', '-o', out / file(mod, '.olean'), file(mod, '.lean')], cwd=here, env=env, check=True)
        check(out / file(mod, '.olean'), row['olean'])
    for mod in receipt['kernelChecked']:
        subprocess.run([sdk / 'bin/leanchecker', mod], cwd=out, env=env, check=True)
