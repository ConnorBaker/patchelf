"""Compare first RUNPATH on one versioned GNU dependency, its file readers and a fresh process."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / 'editor/tests'))
from comparison import library, sections


def digest(data):
    return hashlib.sha256(data).hexdigest()


def call(args, env):
    return subprocess.run(args, capture_output=True, text=True, env=env)


def check(selected, candidate):
    env = {**os.environ, 'LC_ALL': 'C'}
    for key in ('LD_PRELOAD', 'LD_LIBRARY_PATH', 'LD_AUDIT'):
        env.pop(key, None)
    with tempfile.TemporaryDirectory(prefix='patchelf-kept-window-') as scratch:
        pkg = Path(scratch)
        app, lib = pkg / 'app', pkg / 'lib'
        app.mkdir()
        lib.mkdir()
        version = pkg / 'exports.map'
        version.write_text('ADD_1 { global: base_value; local: *; };')
        library(lib / 'libbase.so', 'int base_value(void) { return 77; }',
                '-Wl,-soname,libbase.so', f'-Wl,--version-script={version}')
        src = app / 'source.so'
        library(src, 'extern int base_value(void); int observe(void) { return base_value(); }',
                '-L' + str(lib), '-lbase', '-Wl,-soname,libguest.so', '-Wl,--spare-dynamic-tags=7')
        requirement = call(['readelf', '-WV', src], env)
        definition = call(['readelf', '-WV', lib / 'libbase.so'], env)
        assert requirement.returncode == definition.returncode == 0
        assert 'File: libbase.so' in requirement.stdout and 'Name: ADD_1' in requirement.stdout
        assert 'Name: ADD_1' in definition.stdout
        original = src.read_bytes()
        head = sections(original)[2]
        dyn, = [s for s in head if s[1] == 6]
        windows = {'dynamic': list(dyn[4:6]), 'linked_pool': list(head[dyn[6]][4:6])}
        probe = 'import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).observe())'
        assert call([sys.executable, '-c', probe, src], env).returncode != 0
        assert call([sys.executable, '-c', probe, src],
                    {**env, 'LD_LIBRARY_PATH': str(lib)}).stdout == '77\n'
        result = {'source': digest(original), 'windows': windows, 'commands': {}}
        for name, binary in [('selected', selected), ('candidate', candidate)]:
            results = {'sha256': digest(binary.read_bytes())}
            for spelling in ('$ORIGIN/../lib', 'libguest.so'):
                for keep in (False, True):
                    out = app / 'out.so'
                    sentinel = b'no output published'
                    out.write_bytes(sentinel)
                    flags = ['--no-clobber-old-sections'] if keep else []
                    proc = call([binary, *flags, '--print-rpath', '--set-rpath', spelling,
                                 '--output', out, src], env)
                    data = out.read_bytes()
                    record = {'exit': proc.returncode, 'stdout': proc.stdout, 'stderr': proc.stderr}
                    if proc.returncode:
                        assert data == sentinel
                        record['destination'] = 'unchanged sentinel'
                    else:
                        record['output'] = digest(data)
                        for kind, (offset, size) in windows.items():
                            delta = [i for i in range(offset, offset + size) if data[i] != original[i]]
                            record[kind + '_changed_bytes'] = len(delta)
                        printed = call([binary, '--print-rpath', out], env)
                        assert printed.returncode == 0 and printed.stdout == spelling + '\n'
                        loadenv = env if spelling.startswith('$ORIGIN') else {**env, 'LD_LIBRARY_PATH': str(lib)}
                        actual = call([sys.executable, '-c', probe, out], loadenv)
                        assert (actual.returncode, actual.stdout) == (0, '77\n')
                        record['provider'] = 77
                    assert src.read_bytes() == original
                    results[('kept ' if keep else 'bare ') + spelling] = record
            result['commands'][name] = results
        return result


if __name__ == '__main__':
    print(json.dumps(check(*(Path(s).resolve() for s in sys.argv[1:])), indent=2))
