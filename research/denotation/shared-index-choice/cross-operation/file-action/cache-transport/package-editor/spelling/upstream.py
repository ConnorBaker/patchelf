"""Compare the two ordinary shell editors with the registered package edit."""
import argparse
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
GRID = runpy.run_path(str(HERE / 'overlap.py'))
SOURCE = GRID['PARENT']
WATCHED = runpy.run_path(str(HERE.parents[3] / 'upstream.py'))['watched']
UPSTREAM = '2b4b49d36b62690860414dd127f567be4f1f3208'


def run(editor):
    repo = Path(subprocess.check_output(
        ['git', '-C', HERE, 'rev-parse', '--show-toplevel'], text=True).strip())
    with tempfile.TemporaryDirectory(prefix='patchelf-spelling-upstream-') as temp:
        work = Path(temp)
        for name in ['patchelf.cc', 'patchelf.h', 'elf.h']:
            (work / name).write_bytes(subprocess.check_output(
                ['git', '-C', repo, 'show', f'{UPSTREAM}:src/{name}']))
        upstream = work / 'patchelf-cpp'
        subprocess.run(['c++', '-std=c++17', '-O2', '-o', upstream, work / 'patchelf.cc'], check=True)
        SOURCE['fixtures'](repo, work)
        original = work / 'strict'
        source = original.read_bytes()
        assert SOURCE['BASE']['first_needed'](source) == (b'libboth.so', b'libother.so')
        for label, command in [('upstream', upstream), ('lean', editor)]:
            dest = work / label / 'result'
            dest.parent.mkdir()
            for name in ['libboth.so', 'libboth.so:x']:
                (dest.parent / name).symlink_to(work / name)
            result = subprocess.run([command, *GRID['REPLACEMENTS'], '--output', dest, original],
                                    capture_output=True, text=True)
            assert result.returncode == 0 and not result.stdout and not result.stderr
            assert original.read_bytes() == source
            contents = dest.read_bytes()
            names = SOURCE['BASE']['first_needed'](contents)
            values = [row[-1] for row in WATCHED(dest)]
            expected = {'upstream': ((b'libboth.so:x', None), [200, 32]),
                        'lean': ((b'libboth.so:x', b'libother.so:x'), [200, 224])}
            assert (names, values) == expected[label]
            SOURCE['loader'](dest)
            print(label, SOURCE['digest'](command.read_bytes()), SOURCE['digest'](contents),
                  names, values, 'provider 11', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('editor', type=Path)
    run(parser.parse_args().editor.resolve())
