"""Observe the same certified DSO with its provider absent, installed and withdrawn."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
GUEST = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
    void *h = dlopen(argv[1], atoi(argv[2]) | RTLD_LOCAL);
    if (!h) {
        const char *err = dlerror();
        if (strstr(err, "libfit.so: cannot open shared object file")) { puts("missing"); return 0; }
        fprintf(stderr, "%s\n", err); return 1;
    }
    int (*call)(void) = dlsym(h, "bound"), (*byte)(void) = dlsym(h, "runtime_byte");
    Dl_info image;
    if (!call || !byte || !dladdr(dlsym(h, "answer"), &image)) return 2;
    printf("%d %d %s\n", call(), byte(), image.dli_fname);
    return 0;
}
"""

def check(work, editor, env, fixture, probe):
    tool = editor/'.lake/build/bin/patchelf'
    with TemporaryDirectory(prefix='patchelf-origin-package-') as name:
        pkg = Path(name)
        guest = pkg/'guest'
        subprocess.run(['cc','-x','c','-','-o',guest,'-ldl'],input=GUEST.encode(),check=True)
        fixture.providers(pkg)
        src, out, predicted = [pkg/f for f in ('original.so','emitted.so','predicted.so')]
        fixture.build(pkg, src, 0, False, True)
        _, va, _, _ = fixture.facts(src.read_bytes())
        fixture.build(pkg, src, va, False, True)
        assert probe(src, '$ORIGIN/void', predicted) == 'qualified'
        shutil.copy(src, out)
        clean = {k:v for k,v in os.environ.items() if not k.startswith('LD_') and k not in ('GLIBC_TUNABLES','PATCHELF_DEBUG')}
        def run(*args, env=clean, cwd=None):
            return subprocess.check_output(args, cwd=cwd, env=env).decode().strip()
        printed = pkg/'printed.so'
        shutil.copy(src, printed)
        assert run(tool, '--print-rpath', '--set-rpath', '$ORIGIN/void', printed) == '$ORIGIN/original-long-provider'
        assert run(tool, '--set-rpath', '$ORIGIN/void', out) == ''
        data = out.read_bytes()
        assert data == predicted.read_bytes() == printed.read_bytes()
        assert run(tool, '--print-needed', out) == 'libfit.so'
        assert run(tool, '--print-rpath', out) == '$ORIGIN/void'
        def observe(label, want, exists, *, shared=out, override=None):
            assert out.read_bytes() == data
            if shared == out:
                actual = run('lean', '-j1', HERE/'Read.lean', cwd=work, env=dict(env, PACKAGE_ORIGIN=str(pkg)))
                assert actual == 'void/libfit.so '+str(exists).lower(), actual
            for mode in [os.RTLD_LAZY, os.RTLD_NOW]:
                effective = dict(clean, LD_LIBRARY_PATH=str(override)) if override else clean
                got = run(guest, shared, str(mode), env=effective)
                assert got == want, (label, want, got)
            print(label, got.replace(str(pkg), '<origin>'), flush=True)
        old = pkg/'original-long-provider'
        observe('original', f'17 36 {old}/libfit.so', False, shared=src)
        observe('missing', 'missing', False)
        dest = pkg/'void'
        dest.mkdir()
        shutil.copy(pkg/'new/libfit.so', dest/'libfit.so')
        observe('installed', f'29 36 {dest}/libfit.so', True)
        observe('LD_LIBRARY_PATH', f'17 36 {old}/libfit.so', True, override=old)
        braces = pkg/'braces.so'
        request = '$' + '{ORIGIN}/void'
        assert probe(src, request, predicted) == 'qualified'
        shutil.copy(src, braces)
        assert run(tool, '--set-rpath', request, braces) == ''
        assert braces.read_bytes() == predicted.read_bytes()
        observe('braced spelling', f'29 36 {dest}/libfit.so', True, shared=braces)
        (dest/'libfit.so').unlink()
        observe('withdrawn', 'missing', False)
        moved = pkg/'moved'
        (moved/'void').mkdir(parents=True)
        relocated = moved/'emitted.so'
        shutil.copy(out, relocated)
        shutil.copy(old/'libfit.so', moved/'void/libfit.so')
        assert relocated.read_bytes() == data
        observe('relocated', f'17 36 {moved}/void/libfit.so', True, shared=relocated)
        print('immutable emitted bytes', hashlib.sha256(data).hexdigest(), flush=True)
