"""Use the pinned Lean SDK, GNU ELF64LE toolchain and the Nix zlib from the receipt."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import io
import os
import shutil
import subprocess
import sys
import tarfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(['git', '-C', here, 'rev-parse', '--show-toplevel'], text=True).strip())
pin = '1621f48b80cfb7032170476f48c108aba22ed255'
batteries = '4af7237d146261353907b06a01b6f3fc06cfa067'
expected = {
    'selected': '889928b7118bd979ba1380d97d3a203014d5bae4c8ca3eba469bf2a75adaf10b',
    'canonical': '3c337252466e53ee68dc0767b8f1ae3981f6d1e01a5f4c16266068c5584fe33a',
    'grouped': 'd670afc9221fc403a0e0353f94463200863aae16c617afc2e6f2b6847279e663',
}

def run(*args, cwd, **kwargs):
    return subprocess.run(args, cwd=cwd, check=True, **kwargs)

def replay(d, mirror, timing):
    audit = 'research/compact-editor/rename-lookup/kept-pool/ordinal.c'
    for revision, component in [(pin, 'editor'), ('8d73bdaf040e7df591120aa35e47e5c1d9021a0e', audit)]:
        payload = subprocess.check_output(['git', '-C', repo, 'archive', revision, component])
        with tarfile.open(fileobj=io.BytesIO(payload)) as archive:
            archive.extractall(d, filter='data')
    editor = d / 'editor'
    proofs = editor / 'proofs'
    table = editor / 'Editor/SymbolHash.lean'
    baseline = table.read_text()
    previous = baseline.replace('namespace Editor.SymbolHash', 'namespace Previous\nopen Editor')
    (d / 'Previous.lean').write_text(previous.replace('end Editor.SymbolHash', 'end Previous'))
    binary = editor / '.lake/build/bin/patchelf'
    for variant, patch in [('selected', None), ('canonical', 'canonical.patch'), ('grouped', 'groups.patch')]:
        table.write_text(baseline)
        if patch:
            run('git', 'apply', '--no-index', here / patch, cwd=d)
        run('lake', 'build', 'patchelf', cwd=editor)
        actual = hashlib.sha256(binary.read_bytes()).hexdigest()
        if actual != expected[variant]:
            raise RuntimeError(f'{variant} executable {actual} differs from recorded AArch64 SDK build')
        if variant != 'grouped':
            shutil.copy2(binary, d / variant)
    if mirror:
        dest = proofs / '.lake/packages/batteries'
        dest.parent.mkdir(parents=True, exist_ok=True)
        run('git', 'clone', '-q', '--local', '--no-hardlinks', '--no-checkout', mirror, dest, cwd=d)
        run('git', 'checkout', '-q', batteries, cwd=dest)
        run('git', 'remote', 'set-url', 'origin', 'https://github.com/leanprover-community/batteries', cwd=dest)
    run('lake', 'build', cwd=proofs)
    run('lake', 'env', 'leanchecker', '--fresh', 'Audit', cwd=proofs)
    path = subprocess.check_output(['lake','env','printenv','LEAN_PATH'], cwd=proofs, text=True).strip()
    env = dict(os.environ, LEAN_PATH=f'{d}:{path}')
    for name in ('Previous','Buckets','EmptyGNU','Schedule','SystemV','Ranks','Scope','CheckFiles'):
        if name != 'Previous':
            shutil.copyfile(here / f'{name}.lean', d / f'{name}.lean')
        run('lean', '-DwarningAsError=true', f'--root={d}', '-o', d/f'{name}.olean', d/f'{name}.lean',
            cwd=proofs, env=env)
    run('leanchecker','--fresh','Scope',cwd=proofs,env=env)
    cases = d/'test'
    cases.mkdir()
    run(sys.executable, '-B', here/'controls.py', d, d/'selected', binary, cases, cwd=d)
    run(sys.executable, '-B', here/'subscriber.py', d, d/'selected', binary, d/'canonical', cases/'bloom', cwd=d)
    run('sh', here/'evaluate.sh', d, cwd=proofs, env=env)
    if timing:
        run(sys.executable, '-B', here/'time.py', d, cwd=d)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--batteries', type=Path, help='optional local Git source mirror')
    parser.add_argument('--timing', action='store_true')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='compact-symbol-groups.') as directory:
        replay(Path(directory), args.batteries, args.timing)
