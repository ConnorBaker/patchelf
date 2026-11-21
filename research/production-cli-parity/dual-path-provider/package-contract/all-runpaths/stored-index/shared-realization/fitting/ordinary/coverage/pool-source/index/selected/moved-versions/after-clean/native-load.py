"""Load the original, source-certified candidate and actual editor outputs in separate AArch64 processes."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import resource
import runpy
import subprocess
import sys
import tempfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(path):
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    process = ctypes.CDLL(None)
    assert process.prctl(4, 0, 0, 0, 0) == 0  # PR_SET_DUMPABLE on Linux
    assert 'libzstd' not in Path('/proc/self/maps').read_text()
    print('before dlopen', flush=True)
    lib = ctypes.CDLL(str(path), mode=os.RTLD_NOW | os.RTLD_LOCAL)
    print('after dlopen', flush=True)
    size = ctypes.c_size_t
    ptr = ctypes.c_void_p
    for name, result, args in [
        ('ZSTD_versionNumber', ctypes.c_uint, []),
        ('ZSTD_compressBound', size, [size]),
        ('ZSTD_compress', size, [ptr, size, ptr, size, ctypes.c_int]),
        ('ZSTD_decompress', size, [ptr, size, ptr, size]),
        ('ZSTD_isError', ctypes.c_uint, [size]),
    ]:
        fn = getattr(lib, name)
        fn.restype, fn.argtypes = result, args
    source = b'pkg ELF example' * 1000
    packed = ctypes.create_string_buffer(lib.ZSTD_compressBound(len(source)))
    n = lib.ZSTD_compress(packed, len(packed), source, len(source), 3)
    assert not lib.ZSTD_isError(n)
    restored = ctypes.create_string_buffer(len(source))
    assert lib.ZSTD_decompress(restored, len(restored), packed, n) == len(source)
    assert restored.raw == source
    print(lib.ZSTD_versionNumber(), len(source), n, sha(restored.raw), flush=True)
    # RTLD_DI_LINKMAP returns a link_map whose first field is the load bias.
    link_map = ctypes.POINTER(ctypes.c_size_t)()
    process.dlinfo.argtypes = [ptr, ctypes.c_int, ptr]
    assert process.dlinfo(lib._handle, 2, ctypes.byref(link_map)) == 0
    if sys.argv[3] != 'None':
        contents = ctypes.string_at(link_map[0] + int(sys.argv[3]), 636 * 2)
        print('VERSYM', len(contents), contents.count(0), sha(contents), flush=True)


def run(original, selected, upstream):
    here = Path(__file__).resolve().parent
    read = runpy.run_path(str(here.parents[1] / 'check-soname-suffix.py'))['dynamic']
    controls = json.loads((here/'results.json').read_text())
    normal = json.loads((here.parents[1]/'moved-cleanup/cases.json').read_text())['installed']
    assert sha(original.read_bytes()) == normal['source']

    def inspect(path):
        data = path.read_bytes()
        row, name, pool = read(data)
        try:
            pointer = row(0x6ffffff0)[1]
        except ValueError:
            pointer = None
        child = subprocess.run([sys.executable, '-IS', __file__, 'load', path, str(pointer)],
                               capture_output=True, text=True, timeout=15)
        return dict(sha256=sha(data), rpath=name(15), strtab_va=row(5)[1], strtab_file=pool,
                    versym_va=pointer, status=child.returncode, calls=child.stdout.splitlines())

    def edit(binary, source, dest):
        sentinel = b'SENTINEL\n'
        dest.write_bytes(sentinel)
        proc = subprocess.run([binary, '--force-rpath', '--set-rpath', '$ORIGIN/../lib',
                               '--output', dest, source], capture_output=True, text=True)
        if proc.returncode:
            assert dest.read_bytes() == sentinel
        return dict(exit=proc.returncode, diagnostic=proc.stderr.strip(),
                    output=inspect(dest) if proc.returncode == 0 else None)

    with tempfile.TemporaryDirectory(prefix='patchelf-versym-native-') as temp:
        t = Path(temp)
        if selected.suffix == '.zst':
            subprocess.run(['zstd', '-dq', selected, '-o', t/'selected'], check=True)
            selected = t/'selected'
            selected.chmod(0o700)
        report = dict(machine=os.uname().machine, page=os.sysconf('SC_PAGE_SIZE'),
                      glibc=os.confstr('CS_GNU_LIBC_VERSION'),
                      selected=sha(selected.read_bytes()), upstream=sha(upstream.read_bytes()), cases={})
        assert report['machine']=='aarch64'
        subprocess.run([sys.executable, here/'inputs.py', original, t/'controls'], check=True)
        for key in ['installed', 'slack', 'word', 'missing']:
            source = original if key == 'installed' else t/'controls'/key
            receipt = normal if key == 'installed' else controls[key]
            assert sha(source.read_bytes()) == receipt['source']
            row, _, _ = read(original.read_bytes())
            cell = row(0x6ffffff0)[2] - 8
            selected_file = t/f'{key}.selected'
            real = edit(selected, source, selected_file)
            if key == 'installed':
                clean = selected_file
            else:
                # At this fixed layout, preserve the sole mutated dynamic entry in
                # the installed edited bytes. Equality to the Lean result is checked by hash.
                clean = t/f'{key}.research'
                data = bytearray((t/'installed.selected').read_bytes())
                assert read(data)[0](0x6ffffff0)[2]-8 == cell
                data[cell:cell+16] = source.read_bytes()[cell:cell+16]
                clean.write_bytes(data)
            assert sha(clean.read_bytes()) == receipt['clean']
            report['cases'][key] = dict(source=inspect(source), certified_clean=inspect(clean),
                                        selected=real, upstream=edit(upstream, source, t/f'{key}.upstream'))
            assert sha(source.read_bytes()) == receipt['source']
        return report


if __name__ == '__main__':
    if sys.argv[1]=='load':
        load(Path(sys.argv[2]))
    else:
        print(json.dumps(run(*map(Path, sys.argv[1:])), indent=2))
