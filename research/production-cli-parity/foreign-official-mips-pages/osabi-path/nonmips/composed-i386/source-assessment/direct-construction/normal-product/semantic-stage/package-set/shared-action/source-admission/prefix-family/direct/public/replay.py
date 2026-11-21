"""Replay the source-family proof with the pinned SDK and optional verified parent."""
import argparse
import graphlib
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for arg in ('repo', 'upstream', 'sdk-bin'):
    parser.add_argument('--' + arg, required=True, type=Path)
parser.add_argument('--parent', type=Path, help='Reuse matching 0834 product/research facets by hash')
args = parser.parse_args()
here = Path(__file__).resolve().parent
sdk = args.sdk_bin.resolve()
def load(name):
    return json.loads(gzip.decompress((here / name).read_bytes()))
def git(repo, *args):
    return subprocess.check_output(['git', '-C', repo.resolve(), *args])
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

rows = load('bindings.json.gz')
routes = load('routes.json.gz')
order = graphlib.TopologicalSorter({n: r['direct'] for n, r in rows.items()}).static_order()
with tempfile.TemporaryDirectory(prefix='i386-source-width-') as tmp:
    directory = Path(tmp)
    work = directory / 'lean'
    work.mkdir()
    (directory / 'version').write_bytes(git(args.repo, 'show', '0834265e405e6e8a8ccaab78c8fdb642c58a1a6c:version'))
    original = work / 'source.elf'
    original.write_bytes(git(args.upstream, 'show', '2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'))
    env = dict(os.environ, LEAN_PATH=str(work), PATH=f"{sdk}:{os.environ['PATH']}", PREFIX_INPUT=str(original))
    def run(*command):
        return subprocess.check_output(command, cwd=work, env=env, text=True, stderr=subprocess.STDOUT)
    fresh = 0
    for name in order:
        row, route = rows[name], routes[name]
        stem = Path(*name.split('.'))
        source = stem.with_suffix('.lean')
        file = work / source
        file.parent.mkdir(parents=True, exist_ok=True)
        if 'local' in route:
            shutil.copyfile(here / route['local'], file)
        elif 'embedded' in route:
            file.write_text(route['embedded'])
        else:
            file.write_bytes(git(args.repo, 'cat-file', 'blob', route['blob']))
            if 'patch' in route:
                subprocess.run(['patch', '--silent', file], cwd=work, input=route['patch'], text=True, check=True)
        assert sha(file) == row['source'], (name, 'source')
        deps = {}
        for item in run('lean', '--deps', source).splitlines():
            child = Path(item)
            if child.is_relative_to(work):
                deps['.'.join(child.relative_to(work).with_suffix('').parts)] = sha(child)
        assert deps == row['direct'], (name, deps)
        exts = {'.olean': row['artifact'], **row.get('facets', {})}
        if args.parent and name != 'PublicWidthCases' and (args.parent / stem.with_suffix('.olean')).is_file():
            assert sha(args.parent / source) == row['source'], name
            for ext in exts:
                path = stem.with_suffix(ext)
                shutil.copyfile(args.parent / path, work / path)
        else:
            output = run('lean', '-s', '131072', '-DwarningAsError=true', '-o', stem.with_suffix('.olean'), source)
            if name == 'PublicWidthCases':
                assert output == (here / 'cases.log').read_text(), output
            else:
                assert 'sorryAx' not in output
            fresh += 1
        for ext, expected in exts.items():
            assert sha(work / stem.with_suffix(ext)) == expected, (name, ext)
    run('leanchecker', 'PublicFamily', 'WidthPublication')
    print(f'{len(rows)} source/artifact pairs and {sum(len(r["direct"]) for r in rows.values())} actual project imports matched; {fresh} rebuilt, both kernels and all nine controls passed.')
