"""Link the package's FileRun entry to the same compiled objects as the native editor."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def logged(path):
    cmd = shlex.split(json.loads(path.read_text())['log'][0]['message'])
    assert cmd[0] == '.>' and Path(cmd[1]).name == 'clang'
    return cmd[1:]


def check(sdk, project, compare, receipt):
    with tempfile.TemporaryDirectory(prefix='patchelf-spelling-enrolled-') as tmp:
        work = Path(tmp)
        native = project / '.lake/build'
        source = work / 'FileRun.lean'
        shutil.copyfile(HERE.parents[2] / source.name, source)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in
                   (native / 'lib/lean', project / '.lake/packages/Cli/.lake/build/lib/lean')))
        generated = work / 'FileRun.c'
        subprocess.run([sdk / 'lean', '-DwarningAsError=true', '-c', generated, source],
                       cwd=work, env=env, check=True)
        old = native / 'ir/Patchelf/Main.c'
        old_obj = str(old) + '.o.export'
        obj = str(generated) + '.o'
        compile_c = logged(Path(old_obj + '.trace'))
        compile_c = [{old_obj: obj, str(old): str(generated)}.get(arg, arg) for arg in compile_c
                     if arg != '-Dlean_setup_args=patchelf_setup_args']
        subprocess.run(compile_c, check=True)
        link = logged(native / 'bin/patchelf.trace')
        enrolled = work / 'enrolled'
        link = [{old_obj: obj, str(native / 'bin/patchelf'): str(enrolled)}.get(arg, arg)
                for arg in link]
        subprocess.run(link, check=True)
        replay = subprocess.check_output([sys.executable, '-B', HERE / 'overlap.py', '--registered', enrolled])
        assert replay == (HERE / 'overlap.jsonl').read_bytes()
        if compare:
            cases = HERE / 'shared-occurrences/cases.py'
            results = subprocess.check_output([sys.executable, '-B', cases, sdk / 'lean', *compare,
                                               '--check-proof', '--registered', enrolled])
            receipt.write_bytes(results)
            print('matched', len(results.splitlines()), 'group source, VM and native cases', flush=True)
        print('compiled FileRun', hashlib.sha256(source.read_bytes()).hexdigest(),
              'native', hashlib.sha256(enrolled.read_bytes()).hexdigest(),
              'matches all', len(replay.splitlines()), 'VM cases')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk', type=Path)
    parser.add_argument('project', type=Path)
    parser.add_argument('--compare', nargs=2, type=Path, metavar=('SINGLE', 'GROUP'))
    parser.add_argument('--receipt', type=Path)
    a = parser.parse_args()
    if bool(a.compare) != bool(a.receipt):
        parser.error('--compare and --receipt must be given together')
    check(a.sdk.resolve(), a.project.resolve(), a.compare, a.receipt)
