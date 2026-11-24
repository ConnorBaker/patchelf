"""Exercise the installed proof package and its normal ELF editor on the same files."""
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PUB = HERE.parents[2] / 'shared-path-inventory/fitting-private/acquisition/publication'
source = runpy.run_path(str(PUB / 'source-case/general/replay.py'))['source']


def check(editor, work):
    tool = editor / '.lake/build/bin/patchelf'
    predicted = work / 'predicted.so'
    output = work / 'published.so'
    fixtures = runpy.run_path(str(PUB / 'query-locality/package.py'))
    probe = lambda src, text, dst: source.probe(editor, os.environ, src, text, dst)
    for label, request, original, expected, _ in fixtures['sources'](work):
        assert probe(original, request, predicted) == 'qualified'
        assert predicted.read_bytes() == expected
        for flags in ([], ['--print-rpath']):
            shutil.copyfile(original, output)
            stdout = subprocess.check_output([tool, *flags, '--set-rpath', request, output])
            assert stdout == ((source.pkg.OLD + '\n').encode() if flags else b'')
            assert output.read_bytes() == expected
            assert subprocess.check_output([tool, '--print-rpath', output]) == (request + '\n').encode()
            assert source.pkg.guest(output) == (29, 36)
        print(f'{label}: constructor, bare/printed files, fresh pathname and running provider agree')

    original = work / 'base.so'
    source.base.denied_write(tool, original)
    stripped = work / 'stripped.so'
    subprocess.run(['strip', '--strip-debug', '-o', stripped, original], check=True)
    assert probe(stripped, source.pkg.NEW, predicted) == 'qualified'
    subprocess.run([tool, '--set-rpath', source.pkg.NEW, stripped], check=True)
    assert stripped.read_bytes() == predicted.read_bytes() and source.pkg.guest(stripped) == (29, 36)

    renamed = work / 'renamed.so'
    data = original.read_bytes()
    assert data.count(b'.dynamic\0') == 1
    renamed.write_bytes(data.replace(b'.dynamic\0', b'.xynamic\0'))
    assert source.pkg.guest(renamed) == (17, 36)
    assert '.dynamic' in probe(renamed, source.pkg.NEW, predicted)
    for flags in ([], ['--print-rpath']):
        output.write_bytes(b'prior')
        result = subprocess.run([tool, *flags, '--set-rpath', source.pkg.NEW, '--output', output, renamed],
                                capture_output=True)
        assert result.returncode and not result.stdout and b'.dynamic' in result.stderr
        assert output.read_bytes() == b'prior'
    print('stripped file qualifies; renamed section retains process behavior and refuses publication')

    provider = runpy.run_path(str(PUB / 'source-case/provider.py'))
    provider['exercise'](source.pkg, original, tool, probe)


if __name__ == '__main__':
    with TemporaryDirectory(prefix='patchelf-release-fitting-') as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
