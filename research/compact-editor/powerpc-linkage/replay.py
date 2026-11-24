"""Reopen the real upstream GNU-package files and optionally run the matching loaders."""
import argparse
import re
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

UPSTREAM = '2b4b49d36b62690860414dd127f567be4f1f3208'
PATH32 = '/foo:/bar:/xxxxxxxxxxxxxxx'


def run(*cmd, rc=0):
    p = subprocess.run(cmd, capture_output=True, timeout=25)
    assert p.returncode == rc, (cmd, p.returncode, p.stdout, p.stderr)
    return p.stdout, p.stderr


def original(repo, path, dest):
    dest.write_bytes(run('git', '-C', repo, 'show', f'{UPSTREAM}:tests/{path}')[0])
    dest.chmod(0o755)


def power64(a, w, arch, loader):
    pkg = w/arch
    pkg.mkdir()
    main, lib = pkg/'main', pkg/'libtest.so'
    original(a.upstream, f'endianness/{arch}/main', main)
    original(a.upstream, f'endianness/{arch}/libtest.so', lib)
    old = run(a.editor, '--print-rpath', main)[0]
    path = str(pkg).encode()
    for flag, name, stdout in [([], 'bare', b''), (['--print-rpath'], 'print', old)]:
        assert run(a.editor, *flag, '--set-rpath', pkg, '--output', pkg/name, main)[0] == stdout
    run(a.editor, '--shrink-rpath', '--debug', '--output', pkg/'shrunk', pkg/'bare')
    out = (pkg/'shrunk').read_bytes()
    assert out == (pkg/'print').read_bytes() == (pkg/'bare').read_bytes()
    assert run(a.editor, '--print-rpath', pkg/'shrunk')[0] == path + b'\n'
    assert run(a.editor, '--print-needed', pkg/'shrunk')[0] == b'libtest.so\n'
    assert path in run('readelf', '-W', '-d', pkg/'shrunk')[0]
    # GNU readelf locates the original section independently of the Lean editor.
    m = re.search(rb'\.dynstr\s+STRTAB\s+\w+\s+([0-9a-f]+)\s+([0-9a-f]+)',
                  run('readelf', '-W', '-S', main)[0])
    lo, size = (int(n, 16) for n in m.groups())
    src = main.read_bytes()
    assert src[:lo] == out[:lo] and src[lo + size:] == out[lo + size:] and len(src) == len(out)
    if not loader:
        return
    target = 'powerpc64' + ('le' if arch.endswith('le') else '')
    guest = w/(arch+'-sysroot')
    interp = run(a.editor, '--print-interpreter', main)[0].decode().strip()
    installed = guest / interp.lstrip('/')
    installed.parent.mkdir(parents=True)
    shutil.copy2(loader, installed)
    qemu = [a.qemu_dir/('qemu-' + arch), '-L', guest]
    listed = run(*qemu, installed, '--list', pkg/'shrunk')[0]
    assert str(lib).encode() in listed, listed
    _, missing = run(*qemu, installed, '--list', main, rc=127)
    assert b'libtest.so' in missing
    if not a.cc:
        return
    # Unlike upstream's empty _start(), this program returns a defined process status.
    cc = [a.cc, '-target', target+'-linux-musl', '-mabi=elfv2', '-nostdlib', '-O2', '-fuse-ld='+str(a.lld)]
    assembly = pkg/'exit.S'
    assembly.write_text('.abiversion 2\n.text\n.global _start\n.type _start,@function\n_start:\n li 3,99\n li 0,1\n sc\n')
    provider = pkg/'provider.c'
    provider.write_text('int answer(void) { return 41; }\n')
    olddir, newdir = pkg/'old', pkg/'new'
    olddir.mkdir()
    newdir.mkdir()
    provider_name = 'libanswer.so'
    run(*cc, '-shared', '-fPIC', provider, '-Wl,-soname,'+provider_name, '-o', olddir/provider_name)
    shutil.copy2(olddir/provider_name, newdir/provider_name)
    link = ['-fPIE', '-pie', '-Wl,--no-as-needed', '-L'+str(olddir), '-lanswer',
            '-Wl,--enable-new-dtags,-rpath,'+str(olddir), '-Wl,--dynamic-linker,'+interp]
    plain = pkg/'terminating'
    run(*cc, assembly, *link, '-o', plain)
    edited = pkg/'terminating-edited'
    run(a.editor, '--set-rpath', newdir, '--output', edited, plain)
    run(*qemu, plain, rc=99)
    run(*qemu, edited, rc=99)
    calling = pkg/'calling.c'
    calling.write_text('extern int answer(void); void _start(void) { register long n __asm__("r3")=answer(); '
                       'register long e __asm__("r0")=1; __asm__ volatile ("sc" : "+r"(n) : "r"(e) : "memory"); '
                       '__builtin_unreachable(); }\n')
    caller = pkg/'calling'
    run(*cc, calling, *link, '-o', caller)
    assert b'R_PPC64_JMP_SLOT' in run('readelf', '-W', '-r', caller)[0]
    run(*qemu, caller, rc=41)
    sentinel = pkg/'denied'
    sentinel.write_bytes(b'keep')
    _, denied = run(a.editor, '--set-rpath', newdir, '--output', sentinel, caller, rc=1)
    assert b'unsupported ELF relocation ABI' in denied and sentinel.read_bytes() == b'keep'
    (olddir/provider_name).unlink()
    run(*qemu, plain, rc=127)
    run(*qemu, edited, rc=99)
    (newdir/provider_name).unlink()
    run(*qemu, edited, rc=127)


def power32(a, w):
    main, pie = w/'main32', w/'pie32'
    original(a.upstream, 'no-rpath-prebuild/no-rpath-powerpc', main)
    original(a.upstream, 'no-rpath-prebuild/no-rpath-pie-powerpc', pie)
    interpreter = run(a.ppc32_editor, '--print-interpreter', a.ppc32_editor)[0].decode().strip()
    request = ['--page-size', '4096', '--set-interpreter', interpreter, '--set-rpath', PATH32]
    bare = w/'bare32'
    run(a.ppc32_editor, *request, '--output', bare, main)
    stdout, _ = run(a.ppc32_editor, '--print-interpreter', '--print-rpath', *request, '--output', w/'print32', main)
    assert stdout == b'/lib/ld.so.1\n\n' and bare.read_bytes() == (w/'print32').read_bytes()
    assert interpreter.encode() in run('readelf', '-W', '-l', bare)[0]
    assert PATH32.encode() in run('readelf', '-W', '-d', bare)[0]
    assert run(a.ppc32_editor, '--print-needed', bare)[0] == b'libc.so.6\n'
    denied = w/'denied32'
    denied.write_bytes(b'keep')
    assert b'uninspected interpreter memory readers' in run(a.ppc32_editor, *request, '--output', denied, pie, rc=1)[1]
    assert denied.read_bytes() == b'keep'
    if not a.gnu32_lib:
        return
    sysroot = w/'gnu-sysroot'
    (sysroot/'lib').mkdir(parents=True)
    (sysroot/'foo').mkdir()
    shutil.copy2(a.gnu32_lib/'libc.so.6', sysroot/'foo/libc.so.6')
    shutil.copy2(a.gnu32_lib/'ld.so.1', sysroot/'lib/ld.so.1')
    installed = sysroot/interpreter.lstrip('/')
    installed.parent.mkdir(parents=True, exist_ok=True)
    if not installed.exists():
        shutil.copy2(a.gnu32_lib/'ld.so.1', installed)
    for mode in [[], ['-E', 'LD_BIND_NOW=1']]:
        qemu = [a.qemu_dir/'qemu-ppc', '-L', sysroot, *mode]
        run(*qemu, main, rc=127)
        assert run(*qemu, '-E', 'LD_LIBRARY_PATH=/foo', main)[0] == b'Hello world\n'
        assert run(*qemu, bare)[0] == b'Hello world\n'
    (sysroot/'foo/libc.so.6').unlink()
    run(*qemu, bare, rc=127)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('upstream', 'editor', 'ppc32-editor', 'qemu-dir', 'musl-be', 'musl-le', 'cc', 'lld', 'gnu32-lib'):
        p.add_argument('--'+name, type=Path, required=name in ('upstream', 'editor'))
    a = p.parse_args()
    if ((a.gnu32_lib or a.musl_be or a.musl_le) and not a.qemu_dir) or (a.cc and not a.lld):
        p.error('loader controls require --qemu-dir and compilation requires --lld')
    with TemporaryDirectory(prefix='gnu-ppc-') as tmp:
        for arch, loader in [('ppc64', a.musl_be), ('ppc64le', a.musl_le)]:
            power64(a, Path(tmp), arch, loader)
            print(arch, 'passed')
        if a.ppc32_editor:
            power32(a, Path(tmp))
            print('ppc32 passed')
