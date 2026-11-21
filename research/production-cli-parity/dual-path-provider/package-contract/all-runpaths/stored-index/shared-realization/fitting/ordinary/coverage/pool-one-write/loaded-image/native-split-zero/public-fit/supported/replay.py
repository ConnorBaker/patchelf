"""Reconstruct the source-useful fitting qualifier over the bound 86f63c64f parent."""
import argparse
from graphlib import TopologicalSorter
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))
def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()
def link(source, dest):
    try:
        os.link(source.resolve(), dest)
    except OSError:
        shutil.copyfile(source, dest)

def replay(args, work):
    sdk = args.sdk.resolve()
    env = os.environ | {"LEAN_PATH": str(work), "PATH": str(sdk) + os.pathsep + os.environ["PATH"]}
    def run(*command, success=True):
        p = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if success and p.returncode:
            raise RuntimeError(p.stdout)
        return p
    assert 'f72c35b3f637c8c6571d353742168ab66cc22c00' in run(sdk/'lean', '--version').stdout
    modules = read(HERE/'bindings.json.gz')
    changes = read(HERE/'sources.json.gz')
    parent = read(HERE.parent/'bindings.json.gz')['bindings']
    old_upper = args.upper.resolve()
    if args.product:
        product = args.product.resolve()
        tiers = [(old_upper, old_upper), (product, product/'.lake/build/lib/lean'),
                 (product/'.lake/packages/Cli',product/'.lake/packages/Cli/.lake/build/lib/lean')]
    else:
        tiers = [(old_upper, old_upper), (args.lower.resolve(),args.lower.resolve())]
    changed = set()
    for name in TopologicalSorter({k:list(v['direct']) for k,v in modules.items()}).static_order():
        node = modules[name]
        rel = Path(*name.split('.')).with_suffix('.lean')
        dest = work/rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        old = parent.get(name)
        if name in changes:
            dest.write_text(changes[name])
        else:
            root, compiled = next((x,y) for x,y in tiers if (x/rel).is_file() and (y/rel.with_suffix('.olean')).is_file())
            link(root/rel, dest)
        assert digest(dest) == node['source'], name
        rebuild = not old or old['source'] != node['source'] or changed.intersection(node['direct'])
        if rebuild:
            changed.add(name)
            run(sdk/'lean', '-DwarningAsError=true', '-o', rel.with_suffix('.olean'), rel)
        else:
            root, compiled = next((x,y) for x,y in tiers if (x/rel).is_file() and (y/rel.with_suffix('.olean')).is_file())
            assert old['direct'] == node['direct'], name
            for suffix, expected in old['facets'].items():
                facet = compiled/rel.with_suffix(suffix)
                assert digest(facet) == expected, (name,suffix)
                link(facet, dest.with_suffix(suffix))
        assert digest(dest.with_suffix('.olean')) == node['olean'], name
        direct = {}
        for path in map(Path,run(sdk/'lean','--deps',rel).stdout.splitlines()):
            if path.is_relative_to(work):
                direct['.'.join(path.relative_to(work).with_suffix('').parts)] = digest(path)
            else:
                assert path.is_relative_to(sdk.parent/'lib/lean'), path
        assert direct == node['direct'], name
    for name in ['OriginalFamily','VerifyCommand']:
        run(sdk/'leanchecker', name)
    records = read(HERE/'controls.json.gz')
    with tarfile.open(HERE.parent.parent/'fixture-inputs.tar.gz') as archive:
        for name, record in records.items():
            if name == 'bash':
                src = Path(record['original'])
                if not src.exists():
                    print('Bash control skipped (installed original unavailable)')
                    continue
            else:
                src = work/(name+'.so')
                member = next(i for i in archive if Path(i.name).name == src.name)
                src.write_bytes(archive.extractfile(member).read())
            assert digest(src) == record['sourceSHA'], name
            output = work/(name+'.out')
            output.write_bytes(b'SENTINEL')
            p = run(sdk/'lean','--run','VerifyCommand.lean',src,record['request'],output,success=False)
            assert p.returncode == record['status'], (name,p.stdout)
            if p.returncode:
                assert record['diagnostic'] in p.stdout and output.read_bytes() == b'SENTINEL'
            else:
                assert digest(output) == record['outputSHA'] and output.stat().st_size == record['size'], name
            assert digest(src) == record['sourceSHA'], name
            print(name, p.stdout.strip())
    print(f'{len(modules)} modules, {len(changed)} compiled, both kernels passed')

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('sdk', 'upper'):
        p.add_argument('--'+name, type=Path, required=True)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument('--lower',type=Path)
    g.add_argument('--product',type=Path)
    args = p.parse_args()
    with TemporaryDirectory(prefix='fitting-covered-') as tmp:
        replay(args, Path(tmp))
