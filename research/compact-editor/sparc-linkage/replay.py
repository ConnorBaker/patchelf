"""Check the upstream SPARC32PLUS command and independently linked provider package."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

UP = '2b4b49d36b62690860414dd127f567be4f1f3208'
LOADER = '/lib/ld-linux-aarch64.so.1'
PATHS = '/foo:/bar:/xxxxxxxxxxxxxxx'


def run(*args, rc=0):
    env = {k: v for k, v in os.environ.items() if k not in ('LD_BIND_NOW', 'LD_LIBRARY_PATH', 'QEMU_LD_PREFIX', 'QEMU_SET_ENV')}
    p = subprocess.run(args, capture_output=True, timeout=30, env=env)
    assert p.returncode == rc, (args, rc, p.returncode, p.stdout, p.stderr)
    return p.stdout


def change(tool, p, dest, path, old):
    edit = ['--page-size', '4096', '--set-interpreter', LOADER, '--set-rpath', path]
    printed = dest.with_suffix('.printed')
    assert run(tool, *edit, '--output', dest, p) == b''
    assert run(tool, '--print-interpreter', '--print-rpath', *edit, '--output', printed, p) == b'/lib/ld-linux.so.2\n'+old+b'\n'
    assert dest.read_bytes() == printed.read_bytes()
    assert run(tool, '--print-interpreter', '--print-rpath', dest) == (LOADER+'\n'+path+'\n').encode()
    assert run(tool, '--print-needed', p) == run(tool, '--print-needed', dest)
    assert LOADER.encode() in run('readelf', '-Wl', dest) and path.encode() in run('readelf', '-Wd', dest)
    for args in (['-Wr'], ['-WV'], ['-W','--dyn-syms'], ['-x','.plt'], ['-x','.got']):
        assert run('readelf', *args, dest) == run('readelf', *args, p), args
    print(p.name, hashlib.sha256(dest.read_bytes()).hexdigest())


def verify(a, w):
    src = w/'official'
    src.write_bytes(run('git', '-C', a.upstream, 'show', UP+':tests/no-rpath-prebuild/no-rpath-sparc'))
    src.chmod(0o755)
    guest = w/'guest'
    lib = guest/'foo/libc.so.6'
    lib.parent.mkdir(parents=True)
    (guest/'lib').mkdir()
    shutil.copy2(a.libs/'ld-linux.so.2', guest/'lib/ld-linux.so.2')
    (guest/LOADER[1:]).symlink_to('ld-linux.so.2')
    shutil.copy2(a.libs/'libc.so.6', lib)
    edit = ['--page-size','4096','--set-interpreter',LOADER,'--set-rpath',PATHS]
    dest = w/'official.edit'
    denied = w/'unpublished'
    denied.write_bytes(b'keep')
    if a.baseline:
        run(a.baseline, *edit, '--output', denied, src, rc=1)
        assert denied.read_bytes() == b'keep'
    change(a.editor, src, dest, PATHS, b'')
    if a.cpp:
        run(a.cpp, *edit, '--output', w/'cpp', src)
        assert run(a.cpp, '--print-rpath', w/'cpp') == (PATHS+'\n').encode()
    for mode in ([], ['-E','LD_BIND_NOW=1']):
        q = [a.qemu, '-L', guest, *mode]
        run(*q, src, rc=127)
        assert run(*q, '-E','LD_LIBRARY_PATH=/foo', src) == run(*q, dest) == b'Hello world\n'
        if a.cpp:
            p = subprocess.run([*q,w/'cpp'], capture_output=True, timeout=30)
            print('C++', mode, p.returncode, (p.stdout+p.stderr).decode().strip())
    lib.rename(w/'withdrawn')
    run(*q, dest, rc=127)
    (w/'withdrawn').rename(lib)
    pkg = w/'installed'
    shutil.copytree(a.package, pkg)
    # $ORIGIN locates only libanswer. Use the real guest libc directory for
    # the separate GLIBC_2.34 dependency throughout the move.
    change(a.editor, pkg/'app', pkg/'edited', '$ORIGIN/new', b'$ORIGIN/old')
    run(a.editor, *edit, '--output', denied, pkg/'v8', rc=1)
    assert denied.read_bytes() == b'keep'
    for name in (pkg,w/'relocated'):
        if name != pkg:
            pkg.rename(name)
        for mode in ([], ['-E','LD_BIND_NOW=1']):
            q = [a.qemu, '-L', guest, '-E','LD_LIBRARY_PATH='+str(lib.parent), *mode]
            run(*q, name/'v8', rc=37)
            run(*q, name/'app', rc=37)
            run(*q, name/'edited', rc=53)
    (name/'new/libanswer.so').unlink()
    run(*q, name/'edited', rc=127)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ['editor','upstream','package','libs','qemu','baseline','cpp']:
        parser.add_argument('--'+name, type=Path, required=name not in ('baseline','cpp'))
    with TemporaryDirectory(prefix='sparc-gnu-') as tmp:
        verify(parser.parse_args(), Path(tmp))
