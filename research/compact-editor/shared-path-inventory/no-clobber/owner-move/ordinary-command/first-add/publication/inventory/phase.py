"""The selected symbol at the rename phase and file publication after later failures."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from replay import digest, LIB, run, T

with TemporaryDirectory() as scratch:
    directory = Path(scratch)
    for name in ('malloc', 'libc.so.6', 'libbz2.so.1.0', 'absent'):
        (directory / name).write_text(f'{name} {name}\n')
    cases = {
        'undefined-import-hit': ['--rename-dynamic-symbols', directory / 'malloc'],
        'needed-name-only': ['--rename-dynamic-symbols', directory / 'libc.so.6'],
        'soname-only': ['--rename-dynamic-symbols', directory / 'libbz2.so.1.0'],
        'cancel-then-symbol-miss': ['--remove-needed', 'libc.so.6', '--add-needed', 'libc.so.6',
                                    '--rename-dynamic-symbols', directory / 'absent'],
    }
    source = directory / 'consumer.so'
    subprocess.run(['cc', '-shared', '-nostdlib', '-fPIC', '-Wl,--build-id=none,-soname,consumer.so',
                    '-x', 'c', '-', '-o', source], input=b'int answer(void) { return 42; }', check=True)
    data = source.read_bytes()
    assert b'No version information' in subprocess.check_output(['readelf', '-V', source], env=dict(os.environ, LC_ALL='C'))
    traces = {}
    for executable in map(Path, sys.argv[1:]):
        command = executable.resolve()
        records = traces[digest(command)] = {}
        for name, args in cases.items():
            for mode in (0o755, 0o555):
                records[f'{name}/{mode:o}'] = run(directory, command, LIB, args, mode)
        target = directory / 'destination'
        cmd = [command, '--print-rpath', '--add-needed', 'libextra.so', '--output', target, source]
        success = subprocess.run(cmd, capture_output=True)
        assert success.returncode == 0 and b'libextra.so' in subprocess.check_output(['readelf', '-dW', target])
        target.write_bytes(b'previous output')
        for file in (source, target):
            os.utime(file, ns=(T, T))
        failed = subprocess.run([*cmd[:-3], '--clear-symbol-version', 'missing', *cmd[-3:]], capture_output=True)
        assert failed.returncode == 1 and failed.stdout == success.stdout == b'\n'
        assert source.read_bytes() == data and target.read_bytes() == b'previous output'
        assert all(file.stat().st_mtime_ns == T for file in (source, target))
        records['later-version-error'] = dict(status=failed.returncode, stdout=failed.stdout.decode(),
            stderr=failed.stderr.decode(), preserved_input_and_output=True, same_prefix_without_clear=success.returncode)
    print(json.dumps(traces, sort_keys=True, indent=2))
