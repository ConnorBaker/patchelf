"""Compare both upstream O32 packages and a separately linked, versioned installation."""
import argparse
import gzip
import hashlib
import os
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

UPSTREAM = '2b4b49d36b62690860414dd127f567be4f1f3208'
PATHS = '/foo:/bar:/xxxxxxxxxxxxxxx'
HERE = Path(__file__).resolve().parent


def run(*args, rc=0):
    env = {k: v for k, v in os.environ.items() if k not in ('LD_LIBRARY_PATH', 'LD_BIND_NOW', 'QEMU_SET_ENV', 'QEMU_LD_PREFIX')}
    result = subprocess.run(args, capture_output=True, timeout=30, env=env)
    assert result.returncode == rc, (args, result.returncode, result.stdout, result.stderr)
    return result.stdout, result.stderr


def official(a, base, arch, libs):
    w = base/arch
    w.mkdir()
    p, out, printed = w/'source', w/'result', w/'printed'
    p.write_bytes(run('git', '-C', a.upstream, 'show', f'{UPSTREAM}:tests/no-rpath-prebuild/no-rpath-{arch}')[0])
    p.chmod(0o755)
    interp = run(a.editor, '--print-interpreter', a.editor)[0].decode().strip()
    edit = ['--page-size', '4096', '--set-interpreter', interp, '--set-rpath', PATHS]
    if a.baseline:
        denied = w/'declined'
        denied.write_bytes(b'keep')
        assert b'uninspected interpreter memory readers' in run(a.baseline,*edit,'--output',denied,p,rc=1)[1]
        assert denied.read_bytes() == b'keep'
    if a.cpp:
        run(a.cpp, *edit, '--output', w/'upstream', p)
        assert run(a.cpp, '--print-rpath', w/'upstream')[0] == (PATHS+'\n').encode()
    assert run(a.editor, *edit, '--output', out, p)[0] == b''
    assert run(a.editor, '--print-interpreter', '--print-rpath', *edit, '--output', printed, p)[0] == b'/lib/ld.so.1\n\n'
    assert printed.read_bytes() == out.read_bytes()
    assert run(a.editor, '--print-interpreter', out)[0] == (interp+'\n').encode()
    assert run(a.editor, '--print-needed', out)[0] == b'libc.so.6\n'
    dyn = run('readelf', '-Wd', out)[0]
    assert PATHS.encode() in dyn and b'libc.so.6' in dyn
    assert interp.encode() in run('readelf', '-Wl', out)[0]
    # GNU readelf decodes the MIPS primary/PLT GOT slots including symbol/version ordinals.
    for mode in ('-WA', '-Wr', '-WV'):
        assert run('readelf', mode, p)[0] == run('readelf', mode, out)[0], mode
    print(arch, hashlib.sha256(out.read_bytes()).hexdigest())
    if not libs:
        return
    guest = w/'guest'
    (guest/'lib').mkdir(parents=True)
    (guest/'foo').mkdir()
    shutil.copy2(libs/'ld.so.1', guest/'lib/ld.so.1')
    installed = guest/interp.lstrip('/')
    if not installed.exists():
        installed.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(libs/'ld.so.1', installed)
    shutil.copy2(libs/'libc.so.6', guest/'foo/libc.so.6')
    for mode in ([], ['-E', 'LD_BIND_NOW=1']):
        q = [a.qemu_dir/('qemu-'+arch), '-L', guest, *mode]
        run(*q, p, rc=127)
        assert run(*q, '-E', 'LD_LIBRARY_PATH=/foo', p)[0] == b'Hello world\n'
        assert run(*q, out)[0] == b'Hello world\n'
    if a.cpp:
        q = [a.qemu_dir/('qemu-'+arch), '-L', guest]
        cp = subprocess.run([*q, w/'upstream'], capture_output=True, timeout=30)
        print('C++ guest', arch, cp.returncode, (cp.stdout+cp.stderr).decode().strip())
    (guest/'foo/libc.so.6').unlink()
    run(*q, out, rc=127)


def library_package(a, w):
    # Actual files committed by the earlier MIPSEL package comparison.
    packet = HERE.parent.parent/'production-cli-parity/foreign-official-mips-pages/version-filename-origin'
    pkg = w/'package'
    libs = pkg/'libs'
    libs.mkdir(parents=True)
    for name, target in [('source', pkg/'original'), ('libfoo', libs/'libfoo.so'), ('libbar', libs/'libbar.so')]:
        target.write_bytes(gzip.decompress((packet/(name+'.gz')).read_bytes()))
        target.chmod(0o755)
    src, out, printed = pkg/'original', pkg/'program', pkg/'printed'
    edit = ['--force-rpath', '--set-rpath', '$ORIGIN/libs']
    run(a.editor, *edit, '--output', out, src)
    assert run(a.editor, '--print-rpath', *edit, '--output', printed, src)[0] == b'/nonexistent\n'
    assert out.read_bytes() == printed.read_bytes()
    old = b'/nonexistent\0'
    assert src.read_bytes().count(old) == 1 and out.read_bytes() == src.read_bytes().replace(old,b'$ORIGIN/libs\0')
    assert b'$ORIGIN/libs' in run('readelf', '-Wd', out)[0]
    assert run(a.editor, '--print-needed', out)[0] == b'libfoo.so\nlibc.so.6\n'
    for mode in ('-WA', '-Wr', '-WV'):
        assert run('readelf', mode, src)[0] == run('readelf', mode, out)[0], mode
    denied = w/'denied'
    denied.write_bytes(b'keep')
    _, err = run(a.editor, '--remove-rpath', '--output', denied, out, rc=1)
    assert b'position-relative DYNAMIC entry requires transport' in err and denied.read_bytes() == b'keep'
    print('Versioned MIPSEL', hashlib.sha256(out.read_bytes()).hexdigest())
    if not a.le_libs:
        return
    guest = w/'mipsel/guest'
    shutil.copy2(a.le_libs/'libc.so.6', libs/'libc.so.6')
    q = [a.qemu_dir/'qemu-mipsel', '-L', guest]
    run(*q, '-E', 'LD_LIBRARY_PATH='+str(libs), src, rc=46)
    for dest in [pkg, w/'renamed']:
        if pkg != dest:
            pkg.rename(dest)
        for mode in ([], ['-E', 'LD_BIND_NOW=1']):
            assert b'Result is 46' in run(*q, *mode, dest/'program', rc=46)[0]
    (w/'renamed/libs/libbar.so').unlink()
    _, err = run(*q, w/'renamed/program', rc=127)
    assert b'libbar.so' in err


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for option in ['editor', 'upstream', 'qemu-dir', 'be-libs', 'le-libs', 'baseline', 'cpp']:
        p.add_argument('--'+option, type=Path, required=option in ('editor','upstream'))
    args = p.parse_args()
    if (args.be_libs or args.le_libs) and not args.qemu_dir:
        p.error('a guest libc requires --qemu-dir')
    with TemporaryDirectory(prefix='gnu-o32-') as tmp:
        for name, lib in [('mips', args.be_libs), ('mipsel', args.le_libs)]:
            official(args, Path(tmp), name, lib)
        library_package(args, Path(tmp))
