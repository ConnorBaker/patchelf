"""Replay the archived research distribution or an integrated product with this source constructor."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory, TemporaryFile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
NIX = 'e902dab146e77632cd5cf450cb73de07d785511b'
MASTER = '2b4b49d36b62690860414dd127f567be4f1f3208'
DEFAULT_REF = '/nix/store/06vv1xkkvplq5jsbdl7kwacs2ll47myl-patchelf-0.15.2/bin/patchelf'
receipt = json.loads((HERE / 'release.json').read_text())

def run(args, **kwargs):
    subprocess.run(args, check=True, **kwargs)

def output(args, **kwargs):
    return subprocess.check_output(args, text=True, **kwargs).strip()

def archive(repo, ref, dest, *paths):
    with TemporaryFile() as buf:
        run(['git', '-C', repo, 'archive', ref, *paths], stdout=buf)
        buf.seek(0)
        with tarfile.open(fileobj=buf) as contents:
            contents.extractall(dest, filter='data')

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--nixpkgs', type=Path, default=Path.home() / 'Packages/nixpkgs')
parser.add_argument('--nix-patchelf', type=Path, default=Path(DEFAULT_REF))
parser.add_argument('--integrated', help='build an integrated revision with the same registered NixFixup.fromOriginal')
parser.add_argument('--installed', action='store_true', help='also replay the pinned installed Nix outputs')
args = parser.parse_args()
if args.installed and not args.integrated:
    parser.error('--installed uses the integrated NixFixup.fromOriginal source certificate')
assert output(['lean','--version']) == receipt['sdk']
with TemporaryDirectory(prefix='patchelf-nix-fixup-') as tmp:
    stage = Path(tmp)
    editor = stage / 'editor'
    archive(REPO, args.integrated or receipt['commit'], stage, 'editor')
    if not args.integrated:
        run(['git', 'apply', HERE / 'reuse.patch'], cwd=stage)
        for name in ('Shrink.lean', 'Filesystem.lean'):
            shutil.copyfile(HERE / name, editor / 'proofs' / name)
        private = dict(os.environ, GIT_INDEX_FILE=str(stage / 'index'))
        gitdir = output(['git','-C',REPO,'rev-parse','--absolute-git-dir'])
        git = ['git', '--git-dir', gitdir, '--work-tree', stage]
        run([*git, 'read-tree', receipt['commit']], env=private)
        run([*git, 'add', '--', 'editor/proofs'], cwd=stage, env=private)
        assert output([*git, 'write-tree'], env=private) == receipt['distribution']
    run(['./proofs/check'], cwd=editor)
    run(['lake', 'build', 'patchelf'], cwd=editor)
    measure_path = HERE.parents[1] / 'resolution-note/repeat/direct_release.py'
    spec = importlib.util.spec_from_file_location('release_verify', measure_path)
    measured = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(measured)
    actual = measured.measurements(editor, args.integrated or receipt['distribution'], HERE / 'release.json')
    if not args.integrated:
        for key,value in actual.items():
            assert value == receipt[key], (key, value)
    print('Verified research build', json.dumps(actual, sort_keys=True), flush=True)
    generator = 'history.py' if args.integrated else 'prior.py'
    inputs = [editor / 'proofs/Slot.lean'] if args.integrated else []
    run([sys.executable, HERE / generator, REPO, stage / 'Prior.lean', *inputs])
    run(['lake', '-d', 'proofs', 'env', 'lean', '-DmaxHeartbeats=2200000', '-o', stage / 'Prior.olean', stage / 'Prior.lean',
         '-R', stage], cwd=editor)
    libraries = [stage, editor / 'proofs/.lake/build/lib/lean', editor / '.lake/build/lib/lean',
                 editor / 'proofs/.lake/packages/batteries/.lake/build/lib/lean']
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,libraries)))
    run(['leanchecker', '--fresh', 'Prior'], cwd=stage, env=env)
    for key in ('LD_LIBRARY_PATH', 'dontPatchELF', 'PATCHELF_DEBUG'):
        os.environ.pop(key, None)
    (stage / 'reference').write_text(str(args.nix_patchelf.resolve()))
    assert output([args.nix_patchelf, '--version']) == 'patchelf 0.15.2'
    path = 'pkgs/development/tools/misc/patchelf/setup-hook.sh'
    (stage / 'hook.sh').write_text(output(['git','-C',args.nixpkgs,'show',f'{NIX}:{path}'])+'\n')
    setup = output(['git', '-C', args.nixpkgs, 'show', f'{NIX}:pkgs/stdenv/generic/setup.sh'])
    start = setup.index('isELF() {')
    (stage / 'predicate.sh').write_text(setup[start:setup.index('\n}',start)+2]+'\n')
    upstream = stage / 'upstream'
    upstream.mkdir()
    archive(REPO, MASTER, upstream)
    for command in (['./bootstrap.sh'], ['./configure'], ['make','-j4']):
        run(command, cwd=upstream)
    for script in ('package.py', 'linker_script.py', 'write_failure.py', *(['variants.py'] if args.integrated else [])):
        run([sys.executable, HERE / script, stage])
    run(['lake', 'build', 'Editor:shared'], cwd=editor)
    example = 'Client.lean' if args.integrated else 'Check.lean'
    profile = 'variants' if args.integrated else 'pack'
    run(['lean', '--load-dynlib='+str(editor / '.lake/build/lib/libelf__editor_Editor.so'), HERE / example],
        cwd=stage, env=dict(env, NIX_SHRINK_PACKAGES=str(stage / profile)))
    if args.installed:
        run([sys.executable, HERE / 'inventory.py', stage])
        run(['lean', '--load-dynlib='+str(editor / '.lake/build/lib/libelf__editor_Editor.so'), HERE / 'Inventory.lean'],
            cwd=stage, env=dict(env, NIX_FIXUP_CASES=str(stage / 'inventory/cases')))
