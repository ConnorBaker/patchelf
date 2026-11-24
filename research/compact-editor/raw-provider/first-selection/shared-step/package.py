"""Compare both real files' bytes, search order, executable observations and multi-file failure."""
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

check = runpy.run_path(str(Path(__file__).resolve().parents[1]/'package.py'))['check']

def outcomes(tool, path):
    check(tool, path)
    outputs = [(path/name).read_bytes() for name in ('out', 'printed', 'restricted')]
    # An ordinary regular file is used where a path component would have to be a directory.
    blocked = path/'regular'
    blocked.write_bytes(b'package manifest\n')
    def run(*args):
        return subprocess.run(args, cwd=path, capture_output=True, env={k:v for k,v in os.environ.items()
                              if not k.startswith('LD_') and k != 'PATCHELF_DEBUG'})
    one, two = path/'one', path/'two'
    first = str(path/'unused') + ':' + str(path/'b')
    second = str(blocked) + ':' + str(path/'b')
    for name, spelling in [(one, first), (two, second)]:
        run(tool, '--set-rpath', spelling, '--output', name, path/'mixed').check_returncode()
    orig = two.read_bytes()
    result = run(tool, '--print-rpath', '--shrink-rpath', one, two)
    assert result.returncode == 1 and result.stdout == os.fsencode(first+'\n'+second+'\n')
    assert b'not a directory' in result.stderr.lower(), result.stderr
    assert two.read_bytes() == orig and run(tool, '--print-rpath', one).stdout == os.fsencode(str(path/'b')+'\n')
    assert all(run(p).stdout == b'29 43\n' for p in [one, two])
    return outputs, one.read_bytes(), two.read_bytes(), result.stdout, result.stderr

def compare(old, new):
    with TemporaryDirectory(prefix='patchelf-provider-pair-') as tmp:
        path = Path(tmp)/'package'
        path.mkdir()
        before = outcomes(old, path)
        shutil.rmtree(path)
        path.mkdir()
        assert outcomes(new, path) == before
    print('Same files, stdout, execution and late filesystem diagnostic for both commands.')

if __name__ == '__main__':
    compare(*(Path(arg).resolve() for arg in sys.argv[1:]))
