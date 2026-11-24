"""Fresh build, public kernel, declaration walk and lawful-monad equivalence on both source variants."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory, TemporaryFile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
REV = 'dddfd3e8ff7a36963247fffe8920ee9b97792136'
BINARY = ['a6708e5387e4040dd034ac4eded25a188ef666ab1f521330b5ebb0cfc69aad19',
          '44bf3b2c27bce68866523428314aee679eab5aea57c7ade98e5e1468e36fc81c']
analysis = runpy.run_path(str(HERE/'count.py'))
compare = runpy.run_path(str(HERE/'package.py'))['compare']

def run(*cmd, cwd, **opts):
    subprocess.run(cmd, cwd=cwd, check=True, **opts)

with TemporaryDirectory(prefix='patchelf-shared-step-') as tmp, TemporaryFile() as archive:
    work = Path(tmp)
    editor, proofs = work/'editor', work/'editor/proofs'
    run('git', 'archive', REV, 'editor', cwd=REPO, stdout=archive)
    archive.seek(0)
    with tarfile.open(fileobj=archive) as tar:
        tar.extractall(work, filter='data')
    # An existing checkout saves network transfer. Lake still verifies the exact pinned revision.
    batteries = os.environ.get('BATTERIES_GIT')
    if batteries:
        target = proofs/'.lake/packages/batteries'
        target.parent.mkdir(parents=True)
        run('git', 'clone', '--quiet', '--no-hardlinks', '--no-checkout', batteries, target, cwd=work)
        run('git', 'remote', 'set-url', 'origin', 'https://github.com/leanprover-community/batteries', cwd=target)
        run('git', 'checkout', '--quiet', '4af7237d146261353907b06a01b6f3fc06cfa067', cwd=target)
    original = (editor/'Editor/SearchPath.lean').read_text()
    old = original[original.index('def shrink '):original.index('@[extern')].replace('def shrink ', 'private def priorShrink ', 1)
    for idx, native in enumerate(BINARY):
        if idx:
            run('patch', '-p1', '-i', HERE/'candidate.patch', cwd=work)
        run('lake', 'build', 'patchelf', cwd=editor)
        run('lake', 'build', cwd=proofs)
        run('lake', 'env', 'leanchecker', '--fresh', 'Audit', cwd=proofs)
        exe = editor/'.lake/build/bin/patchelf'
        assert hashlib.sha256(exe.read_bytes()).hexdigest() == native
        shutil.copy2(exe, work/native)
        orders = [('Audit', 'Main'), ('Main', 'Audit')] if not idx else [('Audit', 'Main')]
        for modules in orders:
            source, tsv, types = work/'Deps.lean', work/'deps.tsv', work/'types.jsonl'
            imports = ''.join(f'import {m}\n' for m in modules)
            source.write_text(imports+(HERE/'edges.lean.inc').read_text())
            run('lake', 'env', 'lean', source, cwd=proofs,
                env=dict(os.environ, DECL_ENDPOINTS=str(tsv), DECL_TYPES=str(types)))
            if not idx:
                print(modules, analysis['report'](editor, tsv), flush=True)
            if modules[0] == 'Audit':
                typed = dict(json.loads(line) for line in types.read_text().splitlines())
                if not idx:
                    _, declarations = analysis['read'](editor, tsv)
                    api = {n:typed[n] for n,(_,private) in declarations.items() if not private}
                else:
                    diff = [n for n,t in api.items() if typed.get(n) != t]
                    assert not diff, diff
                    print(f'All {len(api)} anchored public declaration types match, including binder names.')
    source = work/'Whole.lean'
    source.write_text('import Editor.SearchPath\nimport Batteries.Lean.LawfulMonad\nimport Init.Data.List.Monadic\n'
                      'namespace Editor.SearchPath\n'+old+(HERE/'equivalence.lean.inc').read_text())
    run('lake', 'env', 'lean', '-DwarningAsError=true', f'--root={work}', '-o', work/'Whole.olean', source, cwd=proofs)
    # A private module is checked in the same Lake import environment as Audit.
    run('lake', 'env', 'sh', '-c', 'export LEAN_PATH="$1:$LEAN_PATH"; exec leanchecker --fresh Whole', 'replay', work, cwd=proofs)
    compare(*(work/n for n in BINARY))
