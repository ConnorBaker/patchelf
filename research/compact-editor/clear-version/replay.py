"""Compare ordinal version fields, native version lookups and linked calls."""
import shutil
import struct
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'editor/tests'))
from comparison import library, run, sections
from rename import fixture, symbol_names

PROBE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) { puts(dlerror()); return 1; }
    int (*plain)(void) = dlsym(h, argv[2]);
    int (*old)(void) = dlvsym(h, argv[2], "V1"), (*latest)(void) = dlvsym(h, argv[2], "V2");
    int (**stored)(void) = dlsym(h, "stored"), (*padding)(void) = dlsym(h,"padding_export_39");
    printf("%d %d %d %d %d\n", plain ? plain() : -1, old ? old() : -1, latest ? latest() : -1,
           (*stored)(), padding ? padding() : -1);
}
'''
GUEST = r'''
#include <stdio.h>
extern int old(void), vapi(void);
__asm__(".symver old,vapi@V1");
int main(void) { printf("%d %d\n",old(),vapi()); }
'''


def check(ref, compact, d):
    provider, guest, probe = (d / n for n in ('libapi.so', 'guest', 'probe'))
    fixture(provider, 'gnu', library)
    run(['cc', '-x', 'c', '-', '-ldl', '-o', probe], data=PROBE)
    run(['cc', '-x', 'c', '-', '-x', 'none', '-L'+str(d), '-lapi',
         '-Wl,-rpath,$ORIGIN', '-o', guest], data=GUEST)
    mapping = d / 'map'
    mapping.write_text('vapi fresh_api\n')
    clear, rename = ['--clear-symbol-version', 'vapi'], ['--rename-dynamic-symbols', mapping]

    def edit(tool, src, args):
        out = d / f'edit-{edit.count}'
        edit.count += 1
        run([tool, *args, '--output', out, src])
        return out
    edit.count = 0

    def read(src, name):
        return tuple(map(int, run([probe, src, name]).stdout.split()))

    def execute(lib, app):
        # Reopen both under their original package names for every process.
        pkg = d / 'package'
        pkg.mkdir(exist_ok=True)
        shutil.copyfile(lib, pkg/'libapi.so')
        shutil.copyfile(app, pkg/'guest')
        (pkg/'guest').chmod(0o755)
        return run([pkg/'guest']).stdout.strip()

    def version_cells(src, name):
        b = src.read_bytes()
        vs = next(s for s in sections(b)[2] if s[1] == 0x6fffffff)
        return [vs[4]+2*i for i, n in enumerate(symbol_names(src, sections)) if n == name]

    source = provider.read_bytes()
    hashrow = next(s for s in sections(source)[2] if s[1] == 0x6ffffff6)
    buckets, first, bloom, _ = struct.unpack_from('<4I', source, hashrow[4])
    pos = symbol_names(provider, sections).index('padding_export_39')
    wire = bytearray(source)
    wire[hashrow[4]+16+8*bloom+4*(buckets+pos-first)+3] ^= 128
    mutant = d/'unreachable-padding.so'
    mutant.write_bytes(wire)
    for src, pad in [(provider,39),(mutant,-1)]:
        assert read(src,'vapi') == (22,11,22,22,pad) and execute(src,guest) == '11 22'
        out = edit(ref,src,clear)
        expected = bytearray(src.read_bytes())
        for cell in version_cells(src,'vapi'):
            struct.pack_into('<H',expected,cell,1)
        assert out.read_bytes() == expected
        assert read(out,'vapi') == (22,-1,-1,22,pad) and execute(out,guest) == '22 22'
    refused = run([compact,*rename,'--output',d/'refused',mutant],ok=False)
    assert refused.returncode and 'GNU hash does not index these symbols' in refused.stderr

    cleared, imported = [edit(ref,f,clear) for f in (provider,guest)]
    assert execute(provider,imported) == '11 11'
    combined, combined_guest = [edit(ref,f,clear+rename) for f in (provider,guest)]
    assert all(out.read_bytes() == edit(ref,src,rename+clear).read_bytes()
               for src,out in [(provider,combined),(guest,combined_guest)])
    assert read(combined,'fresh_api') == (11,-1,-1,11,39) and execute(combined,combined_guest) == '11 11'
    missed = edit(ref,provider,['--clear-symbol-version','fresh_api',*rename])
    assert read(missed,'fresh_api') == (22,11,22,22,39)
    compact_lib, compact_guest = [edit(compact,f,rename) for f in (cleared,imported)]
    assert read(compact_lib,'fresh_api') == (22,-1,-1,22,39) and execute(compact_lib,compact_guest) == '22 22'


if __name__ == '__main__':
    with TemporaryDirectory(prefix='patchelf-clear-version-') as tmp:
        check(*(Path(p).resolve() for p in sys.argv[1:]), Path(tmp))
    print('Ordinal fields, native lookups, relocated pointer and linked calls matched the recorded comparison.')
