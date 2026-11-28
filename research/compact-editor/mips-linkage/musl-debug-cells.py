"""Read MIPS debugger cells from unchanged package code under three actual loaders."""
import argparse
import gzip
import resource
import runpy
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from replay import HERE

rows = runpy.run_path(str(HERE / 'debug-rows.py'))
PAIR, WORD, REL, CELL = (rows[k] for k in ('PAIR', 'WORD', 'REL', 'CELL'))
RX, ABS = 0x4007d8, 0x70000016
PRINTED = b'Hello World\nThis is foo()!\nThis is bar()!\nResult is 46\n'


def originals(source):
    before = bytearray(source)
    pos, base, entries, _ = rows['dynamic'](before)
    i, = [i for i, (tag, _) in enumerate(entries) if tag == 21]
    before[pos+8*i:pos+8*len(entries)] = before[pos+8*(i+1):pos+8*(len(entries)+1)]
    _, _, entries, _ = rows['dynamic'](before)
    a, r, path = (next(i for i, (t, _) in enumerate(entries) if t == tag)
                  for tag in (ABS, REL, 15))
    assert entries[a][1] == base + 8*r + entries[r][1] == CELL

    def with_row(data, i, tag, value):
        result = bytearray(data)
        PAIR.pack_into(result, pos+8*i, tag, value % 2**32)
        return result

    mixed = with_row(before, r, REL, entries[r][1] + 4)
    ignored = with_row(before, a, ABS, RX)
    relative_only = with_row(before, a, 30, 0)
    absolute_only = with_row(before, r, 0x6ffffffb, 0)
    # Each mask identifies observed r_debug destinations (CELL, CELL+4, RX).
    # None denotes a required protection fault at RX before any user observer.
    return {
        'coincident': (before, (1, 1, 1)),
        'mixed': (mixed, (2, 1, 3)),
        'absolute-only': (absolute_only, (1, 1, 1)),
        'relative-only': (relative_only, (1, 0, 1)),
        'absent': (with_row(relative_only, r, 0x6ffffffb, 0), (0, 0, 0)),
        'earlier-relative': (with_row(before, path, REL, CELL+4-base-8*path), (1, 1, 3)),
        'rx-absolute': (ignored, (1, None, None)),
        'rx-early-relative': (with_row(mixed, path, REL, RX-base-8*path), (2, 1, None)),
        'textrel': (with_row(ignored, path, 22, 0), (1, 4, 5)),
        'flags-textrel': (with_row(ignored, path, 30, 4), (1, None, None)),
    }


def check(a, w):
    lib = w / 'lib'
    lib.mkdir()
    package = HERE.parents[1] / 'production-cli-parity/foreign-official-mips-pages/version-filename-origin'
    for name in ('libfoo', 'libbar'):
        (lib / (name+'.so')).write_bytes(gzip.decompress((package / (name+'.gz')).read_bytes()))
    cases = originals(gzip.decompress((package / 'source.gz').read_bytes()))
    probe = w / 'cells.so'
    subprocess.run([a.assembler, '-EL', '-mabi=32', '-march=mips32r2', '-o', w/'cells.o',
                    HERE/'musl-debug-cells.S'], check=True)
    subprocess.run([a.linker, '-EL', '-m', 'elf32ltsmip', '-shared', '--hash-style=sysv',
                    '-init', 'witness_cells', '-soname', 'libprintf-probe.so', '-o', probe,
                    w/'cells.o'], check=True)
    direct = (['-L', a.sysroot], [a.old_musl], [a.new_musl])
    interp = []
    for n, loader in enumerate((a.old_musl, a.new_musl)):
        root = w / ('interp-'+str(n))
        (root/'lib').mkdir(parents=True)
        (root/'lib/ld.so.1').symlink_to(loader)
        interp.append(['-L', root])

    def save(name, data):
        path = w / name
        path.write_bytes(data)
        path.chmod(0o755)
        return path

    def guest(args, f, *, preload=True, trace=False):
        env = ['-E', 'LD_LIBRARY_PATH='+str(lib)]
        env += ['-E', 'LD_PRELOAD='+str(probe)] if preload else []
        return subprocess.run([a.qemu, *(['-strace'] if trace else []), *env, *args, f],
                              capture_output=True, timeout=20)

    def observe(args, f, data, expected):
        p = guest(args, f)
        if expected is None:
            assert p.returncode == -11 and not p.stdout, (f, p)
            trace = guest(args, f, trace=True).stderr
            assert b'si_code=2, si_addr=0x004007d8' in trace, (f, trace[-600:])
            return
        assert (p.returncode, p.stdout, len(p.stderr)) == (46, PRINTED, 24), (f, p)
        frame = struct.unpack('<6I', p.stderr)
        pointers = []
        for i, addr in enumerate((CELL, CELL+4, RX)):
            if expected & (1 << i):
                assert frame[i] > 65535 and frame[i+3] == 1, (f, frame)
                pointers.append(frame[i])
            else:
                initial = WORD.unpack_from(data, rows['backing'](data, addr, 4096))[0]
                assert (frame[i], frame[i+3]) == (initial, 0), (f, addr, frame)
        assert len(set(pointers)) <= 1, (f, frame)

    files = {n: save(n, data) for n, (data, _) in cases.items()}
    bare = [guest(args, files['mixed'], preload=False) for args in direct]
    assert bare[0].returncode == 46 and bare[0].stdout == PRINTED
    assert all(p.returncode == 127 and b'__printf_chk: symbol not found' in p.stderr for p in bare[1:])
    for n, (data, expected) in cases.items():
        for args, want in zip(direct, expected):
            observe(args, files[n], data, want)
        print(n, *expected)
    for n in ('mixed', 'rx-early-relative', 'textrel'):
        data, expected = cases[n]
        observe(interp[0], files[n], data, None if n == 'textrel' else expected[1])
        # QEMU checks the executable and PT_INTERP floating-point ABI before entry.
        p = guest(interp[1], files[n])
        assert p.returncode == 1 and b"Can't find a matching FPU mode" in p.stderr, p
        compatible = bytearray(data)
        abi, = rows['programs'](data, 0x70000003)
        off = rows['word'](data, abi+4) + 7
        assert compatible[off] == 5
        compatible[off] = 0
        observe(interp[1], save('fp-any', compatible), compatible, None if n == 'textrel' else expected[2])
    if a.candidate:
        for n in ('mixed', 'earlier-relative', 'rx-absolute', 'rx-early-relative', 'textrel'):
            data, expected = cases[n]
            output = save('debug', b'keep')
            p = subprocess.run([a.candidate, '--add-debug-tag', '--output', output, files[n]],
                               capture_output=True, timeout=20)
            accepted = n in ('mixed', 'earlier-relative') or (a.worlds and n.startswith('rx-'))
            if not accepted:
                assert p.returncode == 1 and output.read_bytes() == b'keep', (n, p)
                continue
            assert p.returncode == 0, (n, p)
            result = output.read_bytes()
            _, base, active, _ = rows['dynamic'](data)
            _, next_base, after, _ = rows['dynamic'](result)
            assert after == [(21, 0)] + [(t, (v+base-next_base-8) % 2**32 if t == REL else v)
                                        for t, v in active]
            for args, want in zip(direct, expected):
                observe(args, output, result, want)
            if a.rename_editor and n == 'mixed':
                next_file = w/'renamed'
                cmd = [a.rename_editor, '--replace-needed', 'libfoo.so', 'libmoo.so', '--output', next_file, output]
                subprocess.run(cmd, check=True, timeout=20)
                needed = subprocess.check_output([a.rename_editor, '--print-needed', next_file])
                assert needed == b'libmoo.so\nlibc.so.6\n'
                for args in direct:
                    unavailable = guest(args, next_file)
                    assert unavailable.returncode == 127 and b'libmoo.so' in unavailable.stderr, unavailable
                (lib/'libmoo.so').symlink_to('libfoo.so')
                for args, want in zip(direct, expected):
                    observe(args, next_file, next_file.read_bytes(), want)
                (lib/'libmoo.so').unlink()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ('qemu', 'sysroot', 'old-musl', 'new-musl'):
        parser.add_argument('--'+option, required=True, type=lambda s: Path(s).resolve())
    parser.add_argument('--assembler', default='mipsel-linux-gnu-as')
    parser.add_argument('--linker', default='mipsel-linux-gnu-ld')
    parser.add_argument('--candidate', type=lambda s: Path(s).resolve())
    parser.add_argument('--worlds', action='store_true', help='candidate implements loader-world qualification')
    parser.add_argument('--rename-editor', type=lambda s: Path(s).resolve(), help='broader REPLACE for the continuation')
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with TemporaryDirectory(prefix='mips-musl-cells-') as d:
        check(parser.parse_args(), Path(d))
