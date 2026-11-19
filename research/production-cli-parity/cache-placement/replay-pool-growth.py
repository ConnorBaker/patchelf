"""Replay the three half-open pool/PHT boundaries with native ELF64 little-endian fixtures."""
import argparse
import hashlib
import json
import struct
import subprocess
from pathlib import Path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(*command):
    return subprocess.run(command, check=True, capture_output=True)


def geometry(path):
    data = path.read_bytes()
    header = struct.unpack_from('<16sHHIQQQIHHHHHH', data)
    assert header[0][:6] == b'\x7fELF\x02\x01'
    pht = header[5]
    programs = [struct.unpack_from('<IIQQQQQQ', data, pht + i * 56) for i in range(header[10])]
    sections = [struct.unpack_from('<IIQQQQIIQQ', data, header[6] + i * 64) for i in range(header[12])]
    strings = sections[header[13]]
    names = data[strings[4]:strings[4] + strings[5]]
    pool = next(row for row in sections if names[row[0]:].split(b'\0', 1)[0] == b'.dynstr')
    return dict(phoff=pht, first_program_kind=programs[0][0], pool_offset=pool[4], pool_size=pool[5])


parser = argparse.ArgumentParser(description=__doc__)
for name in ('prior', 'compact', 'joined', 'out'):
    parser.add_argument('--' + name, required=True, type=lambda x: Path(x).resolve())
parser.add_argument('--cc', default='cc')
args = parser.parse_args()
out = args.out
out.mkdir(exist_ok=False)
lib = out / 'lib'
lib.mkdir()
fixture = Path(__file__).resolve().parents[3] / 'lean/tests/fixtures/cache-bss.c'
run(args.cc, '-shared', '-fPIC', '-DCACHE_PROBE_LIBRARY', fixture, '-o', lib / 'libcacheprobe.so', '-ldl')
base = out / 'base'
run(args.cc, fixture, '-o', base, '-L' + str(lib), '-lcacheprobe', '-ldl',
    '-Wl,-z,max-page-size=65536,-z,relro,-rpath,' + str(lib))

# Absolute search paths change pool size. Pick padding from the actual table.
for padding in range(8):
    source = out / f'cached-{padding}'
    grown = out / f'grown-{padding}'
    path = ':'.join([str(lib)] * 3) + ':' + 'x' * padding
    run(args.joined, '--set-rpath', path, '--output', grown, base)
    run(args.joined, '--build-resolution-cache', '--output', source, grown)
    old = geometry(source)
    gap = old['phoff'] - old['pool_offset'] - old['pool_size']
    if 4 <= gap <= 7:
        break
else:
    raise RuntimeError('source fixture has no qualifying compact PHT adjacent to the pool')

rows = []
original = sha(source)
for delta in (-1, 0, 1):
    # addNeededMany appends the name, its NUL and a final reserved NUL.
    name = 'Q' * (gap + delta - 2)
    (lib / name).symlink_to('libcacheprobe.so')
    for cut in ('prior', 'compact', 'joined'):
        exe = getattr(args, cut)
        dest = out / f'{cut}-{delta}'
        request = ['--add-needed', name]
        run(exe, *request, '--output', dest, source)
        final = geometry(dest)
        assert final['pool_size'] == old['pool_size'] + len(name) + 2
        assert name in run(exe, '--print-needed', dest).stdout.decode().splitlines()
        status = subprocess.run([dest], cwd=out, capture_output=True).returncode
        rows.append(dict(delta=delta, cut=cut, executable=sha(exe), request=request,
                         output=sha(dest), geometry=final, native_exit=status))
        assert sha(source) == original
    group = rows[-3:]
    if delta <= 0:
        assert len({r['output'] for r in group}) == 1 and all(r['native_exit'] == 0 for r in group)
    else:
        assert [r['geometry']['first_program_kind'] for r in group] == [0, 0, 6]
        assert all(r['native_exit'] != 0 for r in group[:2]) and group[2]['native_exit'] == 0

print(json.dumps(dict(fixture=sha(fixture), source=original, source_geometry=old, runs=rows), indent=2))
