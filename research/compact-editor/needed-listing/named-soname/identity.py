"""Two GNU string tables can agree on the requested identity."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

editor = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(editor / 'tests'))
from comparison import dynamic, library, sections
from named_paths import independent_pool

tool = editor / '.lake/build/bin/patchelf'
with TemporaryDirectory(prefix='patchelf-equal-sonames-') as stage:
    work = Path(stage)
    original = work / 'package.so'
    library(original, 'int evidence(void) { return 83; }', '-Wl,-soname,libjoined.so')
    raw = original.read_bytes()
    pool = dynamic(raw)[0]
    for named in (b'libjoined.so', b'libshadow.so'):
        file = work / 'record.so'
        file.write_bytes(independent_pool(raw, pool.replace(b'libjoined.so', named), sections))
        printed = subprocess.check_output([tool, '--print-soname', file])
        value = subprocess.check_output([sys.executable, '-c',
            'import ctypes, sys; impl = ctypes.CDLL(sys.argv[1]); print(ctypes.CDLL("libjoined.so").evidence())',
            file])
        assert printed == named + b'\n' and value == b'83\n'
        out = work / 'output'
        for flags in ([], ['--no-clobber-old-sections']):
            out.write_bytes(b'untouched')
            result = subprocess.run([tool, *flags, '--set-soname', named, '--output', out, file],
                                    capture_output=True)
            assert result.returncode == 1 and b'named SONAME owners differ' in result.stderr
            assert not result.stdout and out.read_bytes() == b'untouched'
        print(f'{named.decode()} printed, libjoined.so returned 83, both identity requests refused')
