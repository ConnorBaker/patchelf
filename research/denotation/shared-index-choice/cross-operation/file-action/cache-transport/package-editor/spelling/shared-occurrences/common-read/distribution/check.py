"""Rebuild the distributed public file proofs against a built Lean patchelf checkout."""
import argparse
from concurrent.futures import ThreadPoolExecutor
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


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(product, work):
    receipt = json.loads(gzip.decompress((HERE / 'bindings.json.gz').read_bytes()))
    modules = receipt['modules']
    roots = receipt['roots']
    archive = HERE / 'proofs.tar.gz'
    require(sha(archive) == receipt['archive'], 'proof source archive differs')
    prefix = Path(subprocess.check_output(['lean','--print-prefix'], cwd=product, text=True).strip())
    lean = prefix / 'bin/lean'
    require(receipt['lean'] in subprocess.check_output([lean,'--version'], text=True), 'Lean compiler differs')
    cli = product / '.lake/packages/Cli'
    sources = {'product':product, 'Cli':cli, 'proof':work}
    libs = {k:root / '.lake/build/lib/lean' for k,root in sources.items() if k != 'proof'}
    libs['proof'] = work
    env = dict(os.environ, LEAN_PATH=str(work),
               PATH=str(prefix / 'bin') + os.pathsep + os.environ['PATH'])

    files = {n:Path(*n.split('.')).with_suffix('.lean') for n in modules}
    owned = {n for n,row in modules.items() if row['area'] == 'proof'}
    wanted = {str(files[n]) for n in owned}
    with tarfile.open(archive) as tar:
        members = tar.getmembers()
        require(len(members) == len(wanted) and {m.name for m in members} == wanted,
                'archive membership differs from compiler graph')
        for member in members:
            require(member.isfile(), f'unexpected archive entry {member.name}')
            dest = work / member.name
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(tar.extractfile(member).read())

    reached = set()
    todo = list(roots)
    while todo:
        n = todo.pop()
        if n not in reached:
            reached.add(n)
            todo.extend(modules[n]['imports'])
    require(reached == set(modules), 'manifest contains modules outside the public roots')
    for n,row in modules.items():
        area = row['area']
        require(sha(sources[area] / files[n]) == row['source'], f'{n} source differs')
        if area != 'proof':
            # Lean selects one directory per top-level namespace. Two proof modules extend Patchelf.Elf.
            for suffix in row['facets']:
                rel = files[n].with_suffix(suffix)
                (work / rel).parent.mkdir(parents=True,exist_ok=True)
                (work / rel).symlink_to(libs[area] / rel)

    def verify(n):
        row = modules[n]
        source = sources[row['area']] / files[n]
        imports = subprocess.check_output([lean,'--deps',source], cwd=work, env=env,text=True).splitlines()
        resolved = {Path(p).resolve(strict=True) for p in imports if not Path(p).is_relative_to(prefix / 'lib/lean')}
        expected = {libs[modules[d]['area']] / files[d].with_suffix('.olean') for d in row['imports']}
        expected = {p.resolve(strict=True) for p in expected}
        require(resolved == expected, f'{n} resolves different dependencies: {resolved ^ expected}')
        for suffix,digest in row['facets'].items():
            require(sha(libs[row['area']] / files[n].with_suffix(suffix)) == digest, f'{n}{suffix} differs')

    def compile(n):
        file = files[n]
        subprocess.run([lean,'-j1','-DwarningAsError=true','-DmaxHeartbeats=200000',
                        '-o',file.with_suffix('.olean'),file],cwd=work,env=env,check=True)
        verify(n)

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(verify,sorted(reached-owned)))
        pending = set(owned)
        while pending:
            ready = sorted(n for n in pending if pending.isdisjoint(modules[n]['imports']))
            require(ready,'cyclic proof imports')
            list(pool.map(compile,ready))
            pending.difference_update(ready)
    print(f'Checked {len(modules)} project sources and their exact imports and interfaces. '
          f'Compiled {len(owned)} proof sources.',flush=True)
    shutil.copyfile(HERE / 'Audit.lean',work / 'DistributionAudit.lean')
    subprocess.run([lean,'-j1','-DwarningAsError=true','-DmaxHeartbeats=200000',
                    '-o','DistributionAudit.olean','DistributionAudit.lean'],cwd=work,env=env,check=True)
    subprocess.run([prefix / 'bin/leanchecker','--fresh','DistributionAudit'],cwd=work,env=env,check=True)
    print('Fresh kernel check passed.',flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('product',type=Path,help='built candidate lean/ directory containing lakefile.lean')
    args = p.parse_args()
    with TemporaryDirectory(prefix='patchelf-public-proof-') as temp:
        check(args.product.resolve(),Path(temp).resolve())
