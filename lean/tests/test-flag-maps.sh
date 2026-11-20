#!/bin/sh
# Run with PATCHELF_BIN=/path/to/patchelf sh tests/test-flag-maps.sh.
set -eu
tests_dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
: "${PATCHELF_BIN:=$tests_dir/../.lake/build/bin/patchelf}"
bin=$(realpath "$PATCHELF_BIN")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"

cat > exports.c <<'SRC'
int north(void) { return 37; }
int south(void) { return 91; }
int from_north(void) { return north(); }
SRC
printf 'north south\nsouth north\n' > swap.map
printf 'north south\nsouth other\n' > chain.map

# Resolve exported names through the host loader and call through an internal
# relocation as well. Exercise each hash convention separately and together.
for style in sysv gnu both; do
    "${CC:-cc}" -fPIC -shared "-Wl,--hash-style=$style" -o source.so exports.c
    "$bin" --rename-dynamic-symbols swap.map --output "swap-$style.so" source.so
    "$bin" --output "chain-$style.so" --rename-dynamic-symbols chain.map source.so
    python3 - "$style" <<'PY'
import ctypes
import sys

for case, expected in [
    ("swap", {"north": 91, "south": 37, "from_north": 37}),
    ("chain", {"other": 91, "south": 37, "from_north": 37}),
]:
    lib = ctypes.CDLL(f"./{case}-{sys.argv[1]}.so")
    actual = {name: getattr(lib, name)() for name in expected}
    assert actual == expected, (case, actual)
PY
done

for name in alpha beta; do
    printf 'int %s(void) { return 1; }\n' "$name" > "$name.c"
    printf 'V_%s { global: %s; };\n' "$name" "$name" > "$name.ver"
    "${CC:-cc}" -fPIC -shared "-Wl,--version-script=$name.ver,-soname,lib$name.so" \
        -o "lib$name.so" "$name.c"
done
cat > both.c <<'SRC'
extern int alpha(void), beta(void);
int sum(void) { return alpha() + beta(); }
SRC
"${CC:-cc}" -fPIC -shared -o both.so both.c -L. -lalpha -lbeta
"$bin" --replace-needed libalpha.so libbeta.so --replace-needed libbeta.so libalpha.so \
    --output swap.so both.so
"$bin" --replace-needed libalpha.so libbeta.so --replace-needed libbeta.so libgamma.so \
    --output chain.so both.so

python3 - "$bin" <<'PY'
import os
import pathlib
import struct
import subprocess
import sys

def sections(blob):
    assert blob[:6] == b'\x7fELF\x02\x01', "test requires a little-endian ELF64 host"
    base, = struct.unpack_from('<Q', blob, 40)
    stride, count, names_idx = struct.unpack_from('<HHH', blob, 58)
    rows = [struct.unpack_from('<IIQQQQIIQQ', blob, base + stride * i) for i in range(count)]
    names = rows[names_idx]
    strings = blob[names[4]:names[4] + names[5]]
    return {strings[r[0]:].split(b'\0', 1)[0].decode(): (i, base + stride*i, r)
            for i, r in enumerate(rows)}

def observe(blob):
    secs = sections(blob)
    def linked_strings(header):
        row = next(r for i, _, r in secs.values() if i == header[6])
        return blob[row[4]:row[4]+row[5]]
    def string_at(pool, off):
        end = pool.find(b'\0', off)
        assert off < len(pool) and end >= off, ('invalid string-table reference', off, len(pool))
        return os.fsdecode(bytes(pool[off:end]))
    phoff, = struct.unpack_from('<Q', blob, 32)
    stride, count = struct.unpack_from('<HH', blob, 54)
    programs = [struct.unpack_from('<IIQQQQQQ', blob, phoff+i*stride) for i in range(count)]
    def mapped(addr, size):
        file, = [p[2] + addr-p[3] for p in programs
                 if p[0] == 1 and p[3] <= addr and addr+size <= p[3]+min(p[5], p[6])]
        return file
    def rows(pos, size):
        result = []
        for tag, value in struct.iter_unpack('<qQ', blob[pos:pos+size]):
            if tag == 0:
                return result
            result.append((tag, value))
        raise AssertionError('no DT_NULL')
    def versions(pos, pool):
        names = []
        while True:
            _, _, name, _, nxt = struct.unpack_from('<HHIII', blob, pos)
            names.append(string_at(pool, name))
            if nxt == 0:
                return names
            assert nxt >= 16
            pos += nxt
    _, _, dyn = secs['.dynamic']
    _, _, vr = secs['.gnu.version_r']
    shrows = rows(dyn[4], dyn[5])
    pd, = [p for p in programs if p[0] == 2]
    rtrows = rows(mapped(pd[3], pd[5]), pd[5])
    rt = dict(rtrows)
    pos = mapped(rt[5], rt[10])
    pool = blob[pos:pos+rt[10]]
    return ([string_at(linked_strings(dyn), v) for t,v in shrows if t == 1],
            versions(vr[4], linked_strings(vr)),
            [string_at(pool, v) for t,v in rtrows if t == 1],
            versions(mapped(rt[0x6ffffffe],16),pool))

read = lambda name: pathlib.Path(name).read_bytes()
source = read('both.so')
original = observe(source)
assert all(sorted(names) == sorted(original[0]) for names in original)
assert sorted(original[0]) == ['libalpha.so', 'libbeta.so']
for name, target in [('swap', 'libalpha.so'), ('chain', 'libgamma.so')]:
    mapping = {'libalpha.so': 'libbeta.so', 'libbeta.so': target}
    assert observe(read(name + '.so')) == tuple([mapping[x] for x in obs] for obs in original)

# POSIX dependency operands are literal bytes. FF, FE and the encoding of U+FFFD
# can look identical in Lean's text argv. Each source name has its own provider.
bad, other, replacement = b'@\xff', b'@\xfe', '@�'.encode()
for index, (names, pairs) in enumerate([
    ((bad, replacement), [(bad, b'@new-\xff')]),
    ((bad, other), [(bad, b'ignored'), (other, bad), (bad, other)]),
    ((bad, other), [(bad, b'\xff'), (other, b'\xfe')]),
]):
    body = source
    for old, raw in zip((b'libalpha.so', b'libbeta.so'), names):
        assert body.count(old + b'\0') == 1
        body = body.replace(old + b'\0', raw.ljust(len(old) + 1, b'\0'))
    before = observe(body)
    pathlib.Path('raw-source.so').write_bytes(body)
    args = [arg for pair in pairs for arg in ('--replace-needed', *pair)]
    subprocess.run([sys.argv[1], '--output', 'raw-out.so', *args, 'raw-source.so'], check=True)
    mapping = dict(pairs)
    expected = tuple([os.fsdecode(mapping.get(os.fsencode(x), os.fsencode(x))) for x in xs]
                     for xs in before)
    assert observe(read('raw-out.so')) == expected
    directory = pathlib.Path(f'providers-{index}').resolve()
    directory.mkdir()
    for name, provider in zip(names, ('libalpha.so', 'libbeta.so')):
        (directory / os.fsdecode(mapping.get(name, name))).symlink_to(pathlib.Path(provider).resolve())
    subprocess.run([sys.executable, '-c', "import ctypes; assert ctypes.CDLL('./raw-out.so').sum()==2"],
                   env=os.environ | {'LD_LIBRARY_PATH': str(directory), 'LD_BIND_NOW': '1'}, check=True)
    assert read('raw-source.so') == body

# Reuse the same validated subcommand grammar for literal and @file operands.
# Unicode input/output filenames below can look exactly like the two raw names.
bad, dest, genuine = b'\xffkey', b'\xfekey', '�key'
body = source
for old, raw in [(b'libalpha.so', bad), (b'libbeta.so', genuine.encode())]:
    body = body.replace(old + b'\0', raw.ljust(len(old)+1,b'\0'))
baseline = observe(body)
expected = tuple([os.fsdecode(dest) if os.fsencode(n) == bad else n for n in row] for row in baseline)
pathlib.Path(genuine).write_bytes(body)
for prefix in (['-o', 'legacy.so'], ['--output=legacy.so'], ['-olegacy.so']):
    subprocess.run([sys.argv[1], 'replace-needed', *prefix, '--', bad, dest, genuine], check=True)
    assert observe(read('legacy.so')) == expected
pathlib.Path('legacy-source').write_bytes(body)
subprocess.run([sys.argv[1], 'replace-needed', bad, '-o', genuine, dest, 'legacy-source'], check=True)
assert observe(read(genuine)) == expected
# Genuine UTF-8 in a trimmed response file is distinct from FF in its filename.
pathlib.Path(os.fsdecode(b'response-\xff')).write_bytes(b'  '+genuine.encode()+b'\n')
pathlib.Path('response-�').write_bytes(b'the wrong response')
subprocess.run([sys.argv[1], 'replace-needed', b'@response-\xff', dest, '--output', 'legacy.so',
                'legacy-source'], check=True)
assert observe(read('legacy.so')) == tuple([os.fsdecode(dest) if n == genuine else n for n in row]
                                         for row in baseline)
# An unsupported raw filename must never overwrite the similarly rendered UTF-8 path.
pathlib.Path('output-�').write_bytes(b'sentinel')
r = subprocess.run([sys.argv[1], 'replace-needed', bad, dest, '-o', b'output-\xff', 'legacy-source'],
                   capture_output=True)
assert r.returncode != 0 and read('output-�') == b'sentinel' and not os.path.exists(b'output-\xff')

# Switch just the version section to a second pool. Give the same offsets
# different names so accidental lookup in .dynstr changes the result.
_, _, ds = sections(source)['.dynstr']
other = source[ds[4]:ds[4]+ds[5]].replace(b'libalpha.so', b'libfirst.so').replace(b'libbeta.so', b'libnext.so')
pathlib.Path('pool').write_bytes(other)
subprocess.run([os.environ.get('OBJCOPY', 'objcopy'), '--add-section', '.vstrings=pool',
                'both.so', 'linked.so'], check=True)
blob = bytearray(read('linked.so'))
secs = sections(blob)
index, header, _ = secs['.vstrings']
struct.pack_into('<I', blob, header + 4, 3)  # SHT_STRTAB
struct.pack_into('<I', blob, secs['.gnu.version_r'][1] + 40, index)
pathlib.Path('linked.so').write_bytes(blob)
before = observe(blob)
assert sorted(before[1]) == ['libfirst.so', 'libnext.so']
assert sorted(before[3]) == ['libalpha.so', 'libbeta.so']
# The replacement is an interior suffix in each pool. Appending to just the
# linked pool leaves the runtime vn_file one byte past DT_STRSZ.
suffixes = {'libalpha.so': 'alpha.so', 'libfirst.so': 'first.so'}
subprocess.run([sys.argv[1], '--replace-needed', 'libalpha.so', 'alpha.so',
                '--replace-needed', 'libfirst.so', 'first.so', '--output', 'suffix.so',
                'linked.so'], check=True)
assert observe(read('suffix.so')) == tuple([suffixes.get(x, x) for x in ns] for ns in before)
subprocess.run([sys.argv[1], '--replace-needed', 'libalpha.so', 'libnew.so',
                '--replace-needed', 'libfirst.so', 'version-new.so', '--output', 'result.so',
                'linked.so'], check=True)
mapping = {'libalpha.so': 'libnew.so', 'libfirst.so': 'version-new.so'}
assert observe(read('result.so')) == tuple([mapping.get(x, x) for x in obs] for obs in before)
PY

# Pin upstream cache behavior on the version-free, no-growth suffix path.
# Compare the ELF notes and use the public getter for the changed name.
printf 'int key(void) { return 7; }\n' | "${CC:-cc}" -x c - -shared -fPIC -nostdlib \
    -Wl,-soname,libalpha.so -o libalpha.so
printf 'extern int key(void); int use(void) { return key(); }\n' | "${CC:-cc}" -x c - -shared -fPIC -nostdlib \
    -L. -Wl,--no-as-needed,-lalpha,-rpath,'$ORIGIN' -o unversioned.so
"$bin" --build-resolution-cache --output unversioned-cache.so unversioned.so
"$bin" --replace-needed libalpha.so alpha.so --output suffix-cache.so unversioned-cache.so
objcopy="${OBJCOPY:-objcopy}"
"$objcopy" --dump-section .note.nixos.ldcache=before.cache unversioned-cache.so inspection.so
"$objcopy" --dump-section .note.nixos.ldcache=after.cache suffix-cache.so inspection.so
cmp before.cache after.cache
[ "$("$bin" --print-needed suffix-cache.so)" = alpha.so ]
