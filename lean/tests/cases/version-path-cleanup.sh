#!/bin/sh -eu
# Inputs have a versioned export and a Nix store reference in RUNPATH.
cd "$(dirname "$0")/.."
work=scratch/version-path-cleanup
mkdir -p "$work"
old=/nix/store/00000000000000000000000000000000-obsolete/lib
echo 'int example(void) { return 42; }' > "$work/example.c"
for node in EXAMPLE_1 lib; do
    echo "$node { global: example; local: *; }; CHILD { } $node;" > "$work/versions.map"
    "${CC:-cc}" -shared -fPIC -nostdlib "-Wl,--version-script=$work/versions.map" \
        "-Wl,-rpath,$old" "$work/example.c" -o "$work/$node.so"
done
python3 - "$PATCHELF_BIN" "$work" "$old" <<'PY'
from pathlib import Path
import ctypes
import struct
import subprocess
import sys

binary, directory, old = sys.argv[1:]
work = Path(directory).resolve()
old = old.encode()
original = (work / 'EXAMPLE_1.so').read_bytes()
if original[:6] != b'\x7fELF\x02\x01':
    sys.exit(77)

def tables(data):
    shoff, = struct.unpack_from('<Q', data, 40)
    size, count = struct.unpack_from('<HH', data, 58)
    rows = [struct.unpack_from('<IIQQQQIIQQ', data, shoff+i*size) for i in range(count)]
    defs, = (r for r in rows if r[1] == 0x6ffffffd)
    pool = rows[defs[6]]
    position = defs[4]
    auxiliaries = []
    for _ in range(defs[7]):
        n, = struct.unpack_from('<H', data, position+6)
        first, next_def = struct.unpack_from('<II', data, position+12)
        aux = position + first
        names = []
        for _ in range(n):
            off, step = struct.unpack_from('<II', data, aux)
            start = pool[4] + off
            names.append((aux, off, data[start:data.index(0, start, pool[4]+pool[5])]))
            aux += step
        auxiliaries.append(names)
        position += next_def
    return defs[4], pool[4], auxiliaries

def edit(name, source, args):
    out = work / (name+'.out')
    before = source.read_bytes()
    subprocess.run([binary, *args, '--output', str(out), str(source)], check=True)
    assert source.read_bytes() == before
    return out

def resolve(file, version):
    lib = ctypes.CDLL(str(file))
    lookup = ctypes.CDLL(None).dlvsym
    lookup.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
    lookup.restype = ctypes.c_void_p
    fn = lookup(lib._handle, b'example', version)
    assert fn and ctypes.CFUNCTYPE(ctypes.c_int)(fn)() == 42, (file, version)

src = work / 'EXAMPLE_1.so'
definition, pool, names = tables(original)
assert len(names[-1]) == 2 and names[-1][1][2] == b'EXAMPLE_1'
for name, args, marker in [('fit', ['--set-rpath', '/lib'], False),
                           ('grow', ['--set-rpath', '/lib/'+'L'*100], False),
                           ('shrink', ['--shrink-rpath'], False),
                           ('remove', ['--remove-rpath'], True)]:
    out = edit(name, src, args)
    changed = out.read_bytes()
    assert (old in changed) == marker
    assert [[x[2] for x in n] for n in tables(changed)[2]] == [[x[2] for x in n] for n in names]
    resolve(out, b'EXAMPLE_1')

# GNU ld shares the version spelling and the path's final suffix. The static
# and dynamic symbol inventory is unchanged by the separate parent-only variant.
natural = work / 'lib.so'
data = natural.read_bytes()
_, base, natural_names = tables(data)
_, offset, label = natural_names[1][0]
assert label == b'lib' and base+offset == data.index(old)+len(old)-3
out = edit('natural-alias', natural, ['--set-rpath', '/other'])
resolve(out, b'lib')

alias = bytearray(original)
field = names[-1][1][0]
struct.pack_into('<I', alias, field, original.index(old)-pool+len(old)-3)
parent = work / 'parent-only.so'
parent.write_bytes(alias)
out = edit('parent-alias', parent, ['--set-rpath', '/other'])
assert tables(out.read_bytes())[2][-1][1][2] == b'lib'
resolve(out, b'EXAMPLE_1')

# Corrupt only the first next-definition displacement. The replacement still
# succeeds through the ordinary allocating path and retains the old occurrence.
broken = bytearray(original)
struct.pack_into('<I', broken, definition+16, 0xfffffff0)
malformed = work / 'malformed.so'
malformed.write_bytes(broken)
assert old in edit('malformed-chain', malformed, ['--set-rpath', '/other']).read_bytes()
PY
