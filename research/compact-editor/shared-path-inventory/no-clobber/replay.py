"""Build a DSO which reopens itself and uses three fixed original file offsets."""
import hashlib
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[3] / 'editor/tests'))
from comparison import sections

SONAME, PATH, INTERP = b'libstable.so\0', b'/old/search\0', b'/old/ld\0'
LONG = '/' + 'x' * 128
LONG_SO = 'lib' + 'p' * 110 + '.so'
GUEST = """
import ctypes as c, sys
dll=c.CDLL(sys.argv[1])
buf=(c.c_ubyte*33)()
assert dll.read_package_anchors(buf)
print(bytes(buf).hex(), dll.package_status())
"""


def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def origins(f):
    b = f.read_bytes()
    rows = sections(b)[2]
    pool = rows[next(r for r in rows if r[1] == 6)[6]]
    phoff, = struct.unpack_from('<Q', b, 32)
    step, count = struct.unpack_from('<HH', b, 54)
    ph = next(i for i in range(phoff, phoff + step*count, step) if struct.unpack_from('<I', b, i)[0] == 3)
    return pool[4], pool[5], struct.unpack_from('<Q', b, ph+8)[0]


def build(f, registered=False, arrange=None, first_needed=False):
    offsets = (0, 0, 0)
    needed = 0
    for _ in range(4):
        defs = [f'-D{k}_OFFSET={n}' for k, n in zip(['SONAME', 'PATH', 'INTERP'], offsets)]
        subprocess.run(['cc', '-fuse-ld=bfd', '-O2', '-fPIC', '-shared', '-Wl,--build-id=none',
                        *(['-DCHECK_FIRST_NEEDED', f'-DNEEDED_INDEX={needed}'] if first_needed else ['-Wl,-soname,libstable.so']),
                        '-Wl,-rpath,/old/search', *defs,
                        *(['-DREGISTER_IN_ELF'] if registered else []),
                        HERE/'package.c', '-ldl', '-o', f], check=True)
        if arrange is not None:
            arrange(f)
        pos, size, interp = origins(f)
        b = f.read_bytes()
        if first_needed:
            first = next(r for r in sections(b)[2] if r[1] == 6)[4]
            tag, index = struct.unpack_from('<QQ', b, first)
            assert tag == 1 and index < 256
        else:
            first, index = b.index(SONAME, pos, pos+size), 0
        now = first, b.index(PATH, pos, pos+size), interp
        if now == offsets and index == needed:
            return offsets
        offsets, needed = now, index
    raise AssertionError('original fixed offsets did not converge')


def guest(f, offsets):
    raw, status = subprocess.check_output([sys.executable, '-c', GUEST, f], text=True).split()
    raw = bytes.fromhex(raw)
    pieces = raw[:13], raw[13:25], raw[25:]
    assert int(status) == (pieces[0] == SONAME and pieces[2] == INTERP)
    b = f.read_bytes()
    assert pieces == tuple(b[i:i+len(p)] for i, p in zip(offsets, pieces))
    return pieces, int(status)


def check(ref, compact, d):
    assert digest(ref) == '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    assert digest(compact) == '515566010fb0ac5786266efc54fe4fd5b84c9c3a5402e2988ce2c187204450ff'
    src = d/'original.so'
    offsets = build(src)
    source = digest(src)
    assert guest(src, offsets) == ((SONAME, PATH, INTERP), 1)
    print('original', source, 'fixed offsets', *offsets, 'section origins', *origins(src))
    requests = [('short-path', '--set-rpath', '/q'), ('long-path', '--set-rpath', LONG),
                ('soname', '--set-soname', LONG_SO), ('remove', '--remove-rpath', None),
                ('equal-interp', '--set-interpreter', '/new/ld'), ('long-interp', '--set-interpreter', LONG)]
    for label, tool, keep in [('upstream', ref, False), ('upstream-keep', ref, True),
                              ('lean', compact, False), ('lean-flag', compact, True)]:
        for key, op, arg in requests:
            query = ('--print-soname' if key == 'soname' else
                     '--print-interpreter' if 'interp' in key else '--print-rpath')
            old = {'--print-soname': SONAME, '--print-interpreter': INTERP, '--print-rpath': PATH}[query][:-1]
            gp = [SONAME, PATH, INTERP]
            if key == 'short-path':
                gp[1] = b'/q\0' + b'X'*8 + b'\0'
            if key == 'long-path':
                gp[1] = b'X'*11 + b'\0'
            if key in ['long-path', 'soname'] and label == 'upstream':
                gp[:2] = [b'Z'*13, b'Z'*12]
            if 'interp' in key:
                if label == 'upstream':
                    gp[2] = b'Z'*8
                if label == 'lean':
                    gp[2] = b'/new/ld\0' if key == 'equal-interp' else bytes(8)
            out = d/'result.so'
            bare = None
            for with_print in [False, True]:
                out.write_bytes(b'unchanged')
                argv = [tool] + (['--no-clobber-old-sections'] if keep else []) + ([query] if with_print else [])
                r = subprocess.run([*argv, op, *([arg] if arg else []), '--output', out, src], capture_output=True)
                if label == 'lean-flag':
                    assert r.returncode == 1 and not r.stdout and out.read_bytes() == b'unchanged'
                    assert b'unsupported or incomplete option --no-clobber-old-sections' in r.stderr
                    continue
                assert r.returncode == 0 and r.stderr == b'', (key, r.stderr)
                assert r.stdout == (old+b'\n' if with_print else b'')
                assert subprocess.check_output([tool, query, out]) == (arg or '').encode()+b'\n'
                if with_print:
                    assert out.read_bytes() == bare
                else:
                    bare = out.read_bytes()
            if label != 'lean-flag':
                observed, status = guest(out, offsets)
                assert observed == tuple(gp), (label, key, observed)
                print(label, key, 'active pool/size/interp', *origins(out), 'status', status,
                      'anchors', *(repr(x) for x in observed))
    assert digest(src) == source
    print('48 public invocations; 12 missing-option refusals preserved destination')
    declared = d/'declared.so'
    offsets = build(declared, True)
    assert guest(declared, offsets) == ((SONAME, PATH, INTERP), 1)
    for spelling in ['/new/ld', LONG]:
        out = d/'declared-edited.so'
        subprocess.run([compact, '--set-interpreter', spelling, '--output', out, declared], check=True)
        assert subprocess.check_output([compact, '--print-interpreter', out]) == spelling.encode()+b'\n'
        assert guest(out, offsets) == ((SONAME, PATH, INTERP), 1)
        assert origins(out)[2] != offsets[2]
        result = subprocess.check_output([sys.executable, '-c',
            "import ctypes as c,sys; print(bytes((c.c_char*8).in_dll(c.CDLL(sys.argv[1]), 'retained_interp_a')).hex())", out], text=True).strip()
        assert bytes.fromhex(result) == INTERP
        print('lean original ELF-declared interpreter', offsets[2], 'active', origins(out)[2],
              'fixed-file and mapped object agree; package status 1')


if __name__ == '__main__':
    ref, lean = (Path(x).resolve() for x in sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix='elf-no-clobber-') as tmp:
        check(ref, lean, Path(tmp))
