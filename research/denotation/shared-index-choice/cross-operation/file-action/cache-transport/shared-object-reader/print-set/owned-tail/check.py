from pathlib import Path
import argparse, tempfile, runpy
import struct, subprocess
parser = argparse.ArgumentParser(description='Check source-backed LOAD suffixes on repository case 61')
parser.add_argument('editor', type=Path)
editor = parser.parse_args().editor.resolve()
scratch = tempfile.TemporaryDirectory()
d = Path(scratch.name)
fixture = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'check.py'))
live = fixture['fixtures'](d, editor)

def ph(b):
    ph = struct.unpack_from('<Q', b, 32)[0]
    return [(ph + 56 * i, struct.unpack_from('<II6Q', b, ph + 56 * i)) for i in range(struct.unpack_from('<H', b, 56)[0])]

def last(b):
    return max((q for q in ph(b) if q[1][0] == 1), key=lambda q: q[1][3])

def cover(b):
    return max((p[2] + p[5] for _, p in ph(b) if p[0] and p[5]), default=0)
src = (d / 'wide').read_bytes()
for case in ['wide', 'nonzero', 'bss', 'missing']:
    b = bytearray(src)
    if case == 'nonzero':
        b[-512:] = bytes((x % 251 for x in range(512)))
    if case == 'bss':
        o, p = last(b)
        struct.pack_into('<Q', b, o + 32, p[5] - 512)
        del b[-512:]
    if case == 'missing':
        del b[-1:]
    s = d / case
    s.write_bytes(b)
    out = d / (case + '.out')
    out.write_bytes(b'sentinel')
    r = subprocess.run([editor, '--add-needed', 'libc.so.6', '--output', out, s], capture_output=True)
    a = out.read_bytes()
    assert s.read_bytes() == b
    if case == 'missing':
        assert r.returncode != 0 and a == b'sentinel' and (b'emitted ELF extends past its file-backed data' in r.stderr)
    else:
        assert r.returncode == 0 and live(out) == [47, [[1, 'libc.so.6'], [29, '/old']]]
        assert cover(a) <= len(a)
        if case == 'bss':
            assert any((q[0] == 1 and q[2:4] == p[2:4] and (q[5:7] == (p[5] - 512, p[6])) for _, q in ph(a)))
        else:
            assert a[-501:] == b[-501:] and len(a) == len(b)
    print(case, 'rc', r.returncode, r.stderr, 'sizes', len(b), len(a), 'LOAD', last(b)[1][2:7], last(a)[1][2:7] if a != b'sentinel' else None, 'extent', cover(b), cover(a) if a != b'sentinel' else None, 'shared', len(a) == len(b) and b[-512:] == a[-512:])
scratch.cleanup()
