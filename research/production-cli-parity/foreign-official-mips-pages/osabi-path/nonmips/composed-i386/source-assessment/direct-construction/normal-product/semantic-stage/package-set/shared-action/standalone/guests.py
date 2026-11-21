"""Execute the ordinary outputs on a stock i386 loader with its matching libc."""
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


def check(qemu, loader, libc, files, receipt_dir):
    env = {'PATH': os.environ['PATH'], 'LC_ALL': 'C'}
    qemu = qemu.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        lib = root / 'guest' / 'lib'
        lib.mkdir(parents=True)
        (root / 'libs').mkdir()
        shutil.copy2(loader, lib / 'ld-linux.so.2')
        shutil.copy2(libc, lib / 'libc.so.6')
        shutil.copy2(files / 'app', root / 'app')
        (root / 'app').chmod(0o755)

        def execute(*argv):
            return subprocess.run([qemu, '-E', 'LD_DEBUG=bindings', *argv],
                                  cwd=root, env=env, capture_output=True, text=True)

        for name, expected in json.loads((receipt_dir / 'guest.json').read_text()).items():
            shutil.copyfile(files / name, root / 'libconsumer.so')
            dst = root / ('libs' if name.startswith('absent.so') else '') / 'libdep.so'
            shutil.copyfile(files / 'libdep.so', dst)
            loaded = execute('-L', 'guest', './app')
            bindings = [s.split(':', 1)[1].strip().replace(str(root), 'GUEST')
                        for s in loaded.stderr.splitlines() if 'libconsumer.so [0] to' in s and 'answer' in s]
            dst.unlink()
            absent = execute('-L', 'guest', './app')
            assert [loaded.returncode, *bindings, absent.returncode] == expected, name
            assert 'libdep.so: cannot open' in absent.stderr, name

        for name in json.loads((receipt_dir / 'main-guest.json').read_text()):
            program = root / 'program'
            shutil.copyfile(files / name, program)
            program.chmod(0o755)
            loaded = execute(lib / 'ld-linux.so.2', '--library-path', lib, program)
            assert loaded.returncode == 0 and loaded.stdout == 'Hello world\n', name
            for symbol in ('puts', '__libc_start_main'):
                assert (f"binding file {program} [0] to {lib / 'libc.so.6'} [0]: "
                        f"normal symbol `{symbol}' [GLIBC_2.0]") in loaded.stderr, (name, symbol)
