"""Rebuild one source-acquisition alternative with the release's pinned Lean SDK on PATH."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(['git', '-C', HERE, 'rev-parse', '--show-toplevel'], text=True).strip())
RELEASE = json.loads((ROOT / 'research/compact-editor/resolution-note/repeat/direct-named-set.json').read_text())


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def contrary(editor, fixture, env):
    tool = editor / '.lake/build/bin/patchelf'
    fit = runpy.run_path(str(HERE.parent / 'fitting.py'))['source']
    # Two independent GNU NEEDED rows: the package remains editable, whereas the
    # public source theorem deliberately enrolls only one provider.
    old = fixture / 'original-long-provider'
    new = fixture / 'new'
    plus = fixture / 'plus.c'
    plus.write_text('int plus(void) { return 4; }\n')
    run('cc', '-shared', '-nostdlib', '-fPIC', '-Wl,--build-id=none,-soname,libplus.so',
        plus, '-o', old / 'libplus.so')
    shutil.copyfile(old / 'libplus.so', new / 'libplus.so')
    client = fixture / 'pair.c'
    client.write_text('extern int answer(void), plus(void);\nint both(void) {return answer()+plus();}\n')
    src, out = (fixture / n for n in ('pair.so', 'pair-set.so'))
    run('cc', '-shared', '-nostdlib', '-fPIC', '-Wl,--build-id=none,-rpath,' + fit.pkg.OLD,
        client, '-L' + str(old), '-lfit', '-lplus', '-o', src)
    assert fit.probe(editor, env, src, fit.pkg.NEW, fixture / 'unexpected') == "refused original ELF selectors disagree"
    result = run(tool, '--print-rpath', '--set-rpath', fit.pkg.NEW, '--output', out, src, capture_output=True)
    assert result.stdout == (fit.pkg.OLD + '\n').encode()
    for file, expected in [(src, 21), (out, 33)]:
        result = run('python3', '-c', 'import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).both())',
                     file, capture_output=True)
        assert int(result.stdout) == expected
    print('two GNU NEEDED rows: single-provider qualifier refused; live return 21 to 33')


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('variant', choices=['baseline', 'ordered', 'sample', 'pair'])
    cli.add_argument('--batteries', type=Path, help='optional local Git clone of the pinned dependency')
    args = cli.parse_args()
    with TemporaryDirectory(prefix='patchelf-reference-acquisition-') as tmp:
        work = Path(tmp)
        archive = work / 'source.tar'
        run('git', '-C', ROOT, 'archive', '-o', archive, RELEASE['distribution'], 'editor')
        run('tar', '-xf', archive, '-C', work)
        editor = work / 'editor'
        proofs = editor / 'proofs'
        if args.variant != 'baseline':
            run('git', 'apply', HERE / 'ordered.patch', cwd=work)
        if args.variant in ('sample', 'pair'):
            run('git', 'apply', HERE / (args.variant + '.patch'), cwd=work)
        if args.batteries:
            dep = proofs / '.lake/packages/batteries'
            dep.parent.mkdir(parents=True)
            run('git', 'clone', '--quiet', '--no-local', args.batteries, dep)
            run('git', '-C', dep, 'checkout', '-q', '4af7237d146261353907b06a01b6f3fc06cfa067')
            run('git', '-C', dep, 'remote', 'set-url', 'origin', 'https://github.com/leanprover-community/batteries')
        run('lake', 'build', 'patchelf', cwd=editor)
        run('lake', 'build', cwd=proofs)
        run('lake', 'env', 'leanchecker', '--fresh', 'Audit', cwd=proofs)
        native = editor / '.lake/build/bin/patchelf'
        assert hashlib.sha256(native.read_bytes()).hexdigest() == RELEASE['editor_sha256']
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
        lib = [proofs / '.lake/build/lib/lean', editor / '.lake/build/lib/lean',
               proofs / '.lake/packages/batteries/.lake/build/lib/lean']
        env['LEAN_PATH'] = os.pathsep.join(map(str, [work, *lib]))
        equations = [] if args.variant == 'baseline' else ['OperandEquation']
        if args.variant == 'pair':
            equations.append('PairShape')
        for mod in equations:
            shutil.copyfile(HERE / (mod + '.lean'), work / (mod + '.lean'))
            run('lean', '-o', mod + '.olean', mod + '.lean', cwd=work, env=env)
            run('leanchecker', '--fresh', mod, cwd=work, env=env)
        if args.variant == 'pair':
            resident = Path('research/compact-editor/shared-path-inventory/fitting-private/acquisition/'
                            'publication/source-case/two-requests/resident')
            pinned = '9c788bc78eae267696f5c7115374e58f69d3e616'
            run('git', '-C', ROOT, 'archive', '-o', archive, pinned, resident)
            run('tar', '-xf', archive, '-C', work)
            run('git', 'apply', HERE / 'resident.patch', cwd=work)
            stage = work / resident
            search = dict(env, LEAN_PATH=str(stage) + os.pathsep + env['LEAN_PATH'])
            for mod in ['Resident', 'Finish', 'Projected']:
                run('lean', '-DmaxHeartbeats=1500000', '-DwarningAsError=true', '-o', mod + '.olean',
                    mod + '.lean', cwd=stage, env=search)
            run('leanchecker', '--fresh', 'Projected', cwd=stage, env=search)
        run('python3', HERE.parent / 'fitting.py', editor, env=env)
        fixtures = work / 'fixtures'
        fixtures.mkdir()
        source = runpy.run_path(str(HERE.parent / 'fitting.py'))['source']
        source.pkg.providers(fixtures)
        contrary(editor, fixtures, env)


if __name__ == '__main__':
    main()
