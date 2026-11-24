"""Check the shared vacancy predicate and two ordinary relocatable TLS executables."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(['git', '-C', here, 'rev-parse', '--show-toplevel'], text=True).strip())
revision = 'ab3ab3199570756a0223769d25ebb133b0980b8c'
selected = Path(sys.argv[1]).resolve()
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(selected) == '7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b'

def previous(editor, module, fn, binders):
    file = f'Editor/{module}.lean'
    source = subprocess.check_output(['git', '-C', repo, 'show', f'{revision}:editor/{file}'], text=True)
    start = source.index(f'def {fn} (')
    old = source[start:source.index('\n\n', start)]
    with (editor/file).open('a') as out:
        print(f'\nnamespace Editor.{module}', file=out)
        if module == 'Dynamic':
            print('open Header (Writes emit Area Entry)', file=out)
        print('set_option maxRecDepth 20000\nset_option maxHeartbeats 4000000', file=out)
        print(old.replace(f'def {fn} ', 'private def previousChoice ', 1), file=out)
        print(f'\ntheorem choice_eq : @{fn} = @previousChoice := by\n  funext {binders}\n'
              f'  simp only [{fn}, previousChoice, Header.vacant, Bool.and_assoc]\n'
              f'#print axioms choice_eq\nend Editor.{module}', file=out)

with TemporaryDirectory(prefix='section-demand-') as tmp:
    d = Path(tmp)
    editor = d/'editor'
    def run(*args, cwd=editor, **kwargs):
        subprocess.run(args, cwd=cwd, check=True, **kwargs)
    tree = subprocess.check_output(['git', '-C', repo, 'archive', revision, 'editor'])
    run('tar', '-x', cwd=d, input=tree)
    run('git', 'apply', here/'vacancy.patch', cwd=d)
    run('lake', 'build', 'patchelf')
    batteries = repo/'editor/proofs/.lake/packages/batteries'
    if batteries.is_dir():
        clone = editor/'proofs/.lake/packages/batteries'
        clone.parent.mkdir(parents=True,exist_ok=True)
        run('git','clone','-q','--no-hardlinks',batteries,clone)
        run('git','remote','set-url','origin','https://github.com/leanprover-community/batteries',cwd=clone)
    run('./proofs/check')
    trial = editor/'.lake/build/bin/patchelf'
    print('trial native', sha(trial), flush=True)
    for linker in [[], ['-Wl,-z,max-page-size=4096']]:
        pair = []
        for i, tool in enumerate([selected, trial]):
            dest = d/f'package-{len(linker)}-{i}'
            dest.mkdir()
            run(sys.executable, '-B', here/'package.py', tool, dest, *linker)
            run('lake','env','lean','-DwarningAsError=true','--run',here/'Observe.lean',dest/'app')
            pair.append((dest/'quiet').read_bytes())
        assert pair[0] == pair[1]
    previous(editor,'Header','readableTail?','src ps ss metadata old load len stay minimum sameFlags append withinLoad')
    previous(editor,'Dynamic','freshPlace','src payload ps ss metadata support spans alignment pageSize newHeader writable keepSectionResidue')
    run('lake','build','Editor.Dynamic')
    run('lake','env','leanchecker','--fresh','Editor.Dynamic')
