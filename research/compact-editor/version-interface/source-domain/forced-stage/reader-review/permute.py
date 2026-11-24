"""Compare the eight relocated wheel consumers. Writes only under a fresh result directory."""
import hashlib
from pathlib import Path
import shutil
import struct
import subprocess
import sys

editor, captures, output = (Path(x).resolve() for x in sys.argv[1:])
output.mkdir()

def swap_last_needed(data):
    b = bytearray(data)
    assert b[:6] == b'\x7fELF\x02\x01'  # the GNU-linked ELF64 little-endian wheel fixtures
    off, = struct.unpack_from('<Q', b, 32)
    stride, count = struct.unpack_from('<HH', b, 54)
    dyn, = (struct.unpack_from('<Q', b, p + 8)[0] for p in range(off, off + stride*count, stride)
            if struct.unpack_from('<I', b, p)[0] == 2)
    p = dyn
    while struct.unpack_from('<Q', b, p)[0] == 1:
        p += 16
    assert p > dyn and struct.unpack_from('<Q', b, p)[0] == 29
    b[p-16:p+16] = b[p:p+16] + b[p-16:p]
    return b

for profile in ('default-fresh', 'default-resident', 'single-fresh', 'single-resident'):
    captured = captures / profile
    original = (captured / 'original.so').read_bytes()
    readings = []
    for suffix, data in [('', original), ('-swap', swap_last_needed(original))]:
        case = output / (profile + suffix)
        case.mkdir()
        for name in ('args', 'path', 'new'):
            shutil.copy(captured / name, case / name)
        shutil.copytree(captured / 'moved', case / 'moved')
        src, mid, final = case / 'original.so', case / 'mid.so', case / 'moved/relocprobe/engine.so'
        src.write_bytes(data)
        argv = (case / 'args').read_text().splitlines()
        assert argv[0] == '--replace-needed' and argv[3:5] == ['--force-rpath', '--set-rpath']
        def edit(flags, target):
            return subprocess.run([editor, *flags, '--output', target, src], cwd=case, capture_output=True)
        for flags, target in [(argv[3:6], mid), (argv[:-1], final)]:
            r = edit(flags, target)
            assert (r.returncode, r.stdout, r.stderr) == (0, b'', b''), r
        read = subprocess.check_output([editor, '--print-needed', '--print-rpath', final]).splitlines()
        expected = [argv[5].encode(), argv[2].encode()] + ([b'libc.so.6'] if profile.startswith('default') else [])
        assert read == expected
        readings.append(read)
        r = subprocess.run([sys.executable, '-c', 'from relocprobe import answer; print(answer())'],
                           cwd=case / 'moved', capture_output=True, check=True)
        assert (r.stdout, r.stderr) == (b'73\n', b'') and src.read_bytes() == data
        if profile == 'default-fresh' and not suffix:
            sentinel = case / 'existing'
            sentinel.write_bytes(b'sentinel')
            fail = edit([*argv[:5], '@unavailable/path'], sentinel)
            assert fail.returncode == 1 and not fail.stdout and b'unavailable/path' in fail.stderr
            assert sentinel.read_bytes() == b'sentinel'
        print(case.name, hashlib.sha256(data).hexdigest(), '→', hashlib.sha256(final.read_bytes()).hexdigest(), read, '73')
    assert readings[0] == readings[1]
