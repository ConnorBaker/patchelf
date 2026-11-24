"""Exercise a replacement stored in RUNPATH, under GNU BFD or gold, with both hashes."""
from pathlib import Path
from tempfile import TemporaryDirectory
import runpy
import subprocess
import sys

here = Path(__file__).resolve().parent
inspect = runpy.run_path(str(here.parent / 'compare.py'))['inspect']
original_name, requested = 'source-data.so', 'otherABI.so'


def compile_c(args, source):
    subprocess.run(['cc', '-fPIC', '-shared', '-nostdlib', *args], input=source.encode(), check=True)


def prepare(work):
    providers = work / requested
    providers.mkdir()
    exports = work / 'version-script'
    exports.write_text('PKG_1 { global: answer; local: *; };\n')
    for name, value in [(original_name, 31), (requested, 79)]:
        compile_c(['-Wl,--version-script=' + str(exports), '-Wl,-soname,' + name,
                   '-x', 'c', '-', '-o', providers / name], f'int answer(void) {{ return {value}; }}')
    for linker in ['bfd', 'gold']:
        file = work / (linker + '.so')
        compile_c(['-fuse-ld=' + linker, '-Wl,--hash-style=both,-z,max-page-size=4096',
                   '-Wl,-rpath,$ORIGIN/' + requested, '-x', 'c', '-', '-x', 'none',
                   providers / original_name, '-o', file],
                  'extern int answer(void); unsigned char marker=107; int result(void){return answer();}')
        yield linker, file
        stripped = work / (linker + '-stripped.so')
        subprocess.run(['strip', '--strip-unneeded', '-o', stripped, file], check=True)
        yield linker + '-stripped', stripped


def probe(file):
    return subprocess.run([sys.executable, '-c',
        'import ctypes as c,sys; h=c.CDLL(sys.argv[1]); print(h.result(),c.c_ubyte.in_dll(h,"marker").value)',
        file], capture_output=True, text=True, env={'LC_ALL': 'C', 'PATH': '/usr/bin:/bin'})


def check(editor):
    with TemporaryDirectory(prefix='patchelf-two-linkers-') as stage:
        w = Path(stage)
        for variant, src in prepare(w):
            previous, names, pool, base = inspect(src)
            assert probe(src).stdout == '31 107\n' and names[1:] == (original_name.encode(),)*2
            output = w / 'replacement.so'
            cmd = [editor, '--print-needed', '--replace-needed', original_name, requested,
                   '--output', output, src]
            assert subprocess.check_output(cmd) == original_name.encode()+b'\n'
            indices, names, after, pos = inspect(output)
            winner = pool.index(requested.encode()+b'\0')
            assert names == (b'$ORIGIN/'+requested.encode(), requested.encode(), requested.encode())
            assert after == pool and base == pos and indices == (previous[0], winner, winner)
            assert probe(output).stdout == '79 107\n'
            provider = w / requested / requested
            parked = provider.with_name('withdrawn')
            provider.rename(parked)
            assert requested+': cannot open shared object file' in probe(output).stderr
            parked.rename(provider)
            renamed = w / 'renamed.so'
            subprocess.run(['objcopy', '--rename-section', '.dynamic=.xynamic', src, renamed], check=True)
            assert probe(renamed).stdout == '31 107\n'
            listing = [editor, '--print-needed', renamed]
            missing = subprocess.run(listing, capture_output=True)
            assert missing.returncode == 1 and b"cannot find section '.dynamic'" in missing.stderr
            before = renamed.read_bytes()
            rename = [editor, '--replace-needed', original_name, requested, renamed]
            with_print = subprocess.run([editor, '--print-needed', *rename[1:]], capture_output=True)
            assert with_print.returncode == 1 and with_print.stderr == missing.stderr
            assert not with_print.stdout and renamed.read_bytes() == before
            subprocess.run(rename, check=True)
            listed_again = subprocess.run(listing, capture_output=True)
            assert listed_again.returncode == 1 and listed_again.stderr == missing.stderr
            assert probe(renamed).stdout == '79 107\n'
            print(variant, previous, 'to', indices, 'pool at', base, 'provider 31 to 79, marker 107')


if __name__ == '__main__':
    check(Path(sys.argv[1]).resolve())
