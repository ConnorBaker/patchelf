"""Check debugger destinations on first RUNPATH and, optionally, the frozen DYNAMIC-tail constructor."""
import argparse
import gzip
import hashlib
import runpy
import struct
from pathlib import Path
from tempfile import TemporaryDirectory

from replay import HERE, run

rows = runpy.run_path(str(HERE / 'debug-rows.py'))
dynamic, backing, monitor = (rows[n] for n in ('dynamic', 'backing', 'monitor'))
REL, ABS, DEBUG = 0x70000035, 0x70000016, 21
PAIR = struct.Struct('<II')


def check(a, work):
    def save(name, data):
        path = work / name
        path.write_bytes(data)
        path.chmod(0o755)
        return path

    def edit(tool, data, args, success):
        output = save('output', b'keep')
        run(tool, *args, '--output', output, save('input', data), rc=int(not success))
        result = output.read_bytes()
        assert success or result == b'keep'
        return result

    def guest(data, result, lib=None):
        env = ['-E', 'LD_LIBRARY_PATH=' + str(lib)] if lib else []
        for mode in ([], ['-E', 'LD_BIND_NOW=1']):
            run(a.qemu, '-L', a.sysroot, *env, *mode, save('guest', data), rc=result)

    def relative(data, i, target):
        pos, base, _, _ = dynamic(data)
        PAIR.pack_into(data, pos + 8*i, REL, (target-base-8*i) % 2**32)

    official = (HERE.parents[2] / 'tests/no-rpath-prebuild/no-rpath-mipsel').read_bytes()
    assert hashlib.sha256(official).hexdigest() == '312a8b877d4e37b82f0fb412836053ef71d12ab7fe3fdc788846815b903707c1'
    _, _, table, _ = dynamic(official)
    i, = [j for j, (tag, _) in enumerate(table) if tag == DEBUG]
    set_path = ['--set-rpath', '$ORIGIN/providers']
    for target, prior, admitted in [(0x410820, True, True), (0x41081c, False, True),
                                     (0x410824, False, False), (0x4004e0, False, False)]:
        src = bytearray(official)
        relative(src, i, target)
        baseline = edit(a.original, src, set_path, prior)
        out = edit(a.candidate, src, set_path, admitted)
        if not admitted:
            continue
        assert not prior or out == baseline
        assert run(a.candidate, '--print-rpath', save('output', out))[0] == b'$ORIGIN/providers\n'
        guest(src, 0)
        guest(out, 0)
        # Read r_version via the active root, then test the old absolute pointer.
        # GNU main is 0x400510 in this specific linked file. Install the observer
        # in the original before the ordinary edit and run its actual output.
        for addr, deref in [(target, True), (0x410820, False)]:
            observed = src.copy()
            struct.pack_into('<6I', observed, backing(src, 0x400510, 4096),
                             0x3c080000 | addr >> 16, 0x35080000 | addr & 65535, 0x8d080000,
                             0x8d020000 if deref else 0x0008102b, 0x03e00008, 0)
            expected = int(deref or target == addr)
            guest(observed, expected)
            guest(edit(a.candidate, observed, set_path, True), expected)
        print(f'first RUNPATH root {target:#x}, {len(out)} bytes, {hashlib.sha256(out).hexdigest()}')

    if not a.located:
        return
    pkg = HERE.parents[1] / 'production-cli-parity/foreign-official-mips-pages/version-filename-origin'
    lib = work / 'lib'
    lib.mkdir()
    for name in ('libfoo', 'libbar'):
        (lib / (name + '.so')).write_bytes(gzip.decompress((pkg / (name + '.gz')).read_bytes()))
    src = bytearray(gzip.decompress((pkg / 'source.gz').read_bytes()))
    pos, _, old, _ = dynamic(src)
    idx, = [i for i, (tag, _) in enumerate(old) if tag == DEBUG]
    src[pos+8*idx:pos+8*len(old)] = src[pos+8*(idx+1):pos+8*(len(old)+1)]
    _, _, old, _ = dynamic(src)
    abs_i, = [i for i, (tag, _) in enumerate(old) if tag == ABS]
    rel_i, = [i for i, (tag, _) in enumerate(old) if tag == REL]
    path_i, = [i for i, (tag, _) in enumerate(old) if tag == 15]
    add = ['--add-debug-tag']
    dst = dynamic(edit(a.located, src, add, True))[1]
    assert dst == 0x4007d8
    for ignored in (False, True):
        original = src.copy()
        if ignored:
            PAIR.pack_into(original, pos+8*abs_i, ABS, dst)
        for held in (False, True):
            watch = monitor(original, dst, enroll=held)
            guest(watch, 0, lib)
            accepted = not held and (not ignored or a.worlds)
            final = edit(a.located, watch, add, accepted)
            if accepted:
                guest(final, 21, lib)
    # An unknown ABS mapping supplies no read-only evidence. DT_TEXTREL can
    # change protections. An active unaligned, GOT or RX target remains unusable.
    for wrong in ('unknown', 'textrel', 'unaligned', 'got', 'rx'):
        original = src.copy()
        if wrong in ('textrel', 'unknown'):
            PAIR.pack_into(original, pos+8*abs_i, ABS, dst if wrong == 'textrel' else 0x88880000)
            if wrong == 'textrel':
                PAIR.pack_into(original, pos+8*path_i, 22, 0)
        else:
            relative(original, rel_i, {'got': 0x420020, 'unaligned': 0x420011, 'rx': dst}[wrong])
        edit(a.located, original, add, False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('original', 'candidate', 'qemu', 'sysroot', 'located'):
        parser.add_argument('--' + arg, type=lambda p: Path(p).resolve(), required=arg != 'located')
    parser.add_argument('--worlds', action='store_true', help='The optional located binary uses the world-aware reader.')
    with TemporaryDirectory(prefix='o32-debugger-destinations-') as temp:
        check(parser.parse_args(), Path(temp))
