"""Recover frozen sources, optionally reuse the exact source-consistent parent and compile."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile

p = argparse.ArgumentParser(description=__doc__)
for flag in ('repo', 'out', 'mathlib', 'lake', 'parent-imports'):
    p.add_argument('--' + flag, type=Path, required=flag in ('repo', 'out'))
p.add_argument('--prepare-only', action='store_true')
p.add_argument('--root', action='append')
args = p.parse_args()
here = Path(__file__).resolve().parent
out = args.out.resolve()
src, obj = out / 'source', out / 'imports'
out.mkdir(parents=True, exist_ok=False)
src.mkdir()
obj.mkdir()
def load(name):
    return json.loads(gzip.decompress((here / name).read_bytes()))
def sha(data):
    return hashlib.sha256(data).hexdigest()
manifest = load('sources.json.gz')
support = load('source-support.json.gz')
archives, reusable = {}, {}
def build(n):
    if n in reusable:
        return
    e = manifest['modules'][n]
    for dep in e['deps']:
        build(dep)
    if 'path' in e:
        origin = e['path']
        path = here / origin[6:] if origin.startswith('local/') else args.repo / origin
        data = path.read_bytes()
    elif 'archive' in e:
        path = e['archive']
        if path not in archives:
            raw = subprocess.check_output(['git', 'show', manifest['archive_commit'] + ':' + path], cwd=args.repo)
            archives[path] = tarfile.open(fileobj=io.BytesIO(raw), mode='r:*')
        data = archives[path].extractfile(e['member']).read()
    else:
        data = support[n].encode()
    if sha(data) != e['source']:
        raise ValueError('source identity mismatch: ' + n)
    source = src / (n + '.lean')
    source.write_bytes(data)
    artifact = obj / (n + '.olean')
    candidate = args.parent_imports / artifact.name if args.parent_imports else None
    reusable[n] = bool(candidate and candidate.exists() and 'parent_olean' in e
                       and all(reusable[dep] for dep in e['deps'])
                       and sha(candidate.read_bytes()) == e['parent_olean'])
    if reusable[n]:
        artifact.symlink_to(candidate.resolve())
    elif not args.prepare_only:
        if not args.lake or not args.mathlib:
            p.error('compilation requires --lake and --mathlib')
        subprocess.run([args.lake.resolve(), 'env', 'lean', '-DwarningAsError=true',
                        '-R', src, '-o', artifact, source], cwd=args.mathlib,
                       env=dict(os.environ, LEAN_PATH=str(obj)), check=True)
for root in args.root or ['PackageSequenceMain', 'PackageVersionMain', 'RehomeSequenceMain', 'QualifiedProjection']:
    build(root)
print(json.dumps({'sources': len(reusable), 'reused': sum(reusable.values()), 'prepare_only': args.prepare_only}))
