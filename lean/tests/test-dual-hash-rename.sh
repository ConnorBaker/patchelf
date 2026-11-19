#!/bin/sh
# A loader that prefers DT_GNU_HASH can conceal a stale DT_HASH on a dual-hash file.
set -eu
tests=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
bin=$(realpath "${PATCHELF_BIN:-$tests/../.lake/build/bin/patchelf}")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
i=0
while [ "$i" -lt 40 ]; do
    printf 'int s%02d(void) { return %d; }\n' "$i" "$i"
    i=$((i + 1))
done > symbols.c
"${CC:-cc}" -shared -fPIC -Wl,--hash-style=both symbols.c -o input.so
echo 's00 xxxxxxxxx' > map
cp input.so legacy.so
"$bin" rename-dynamic-symbol s00 xxxxxxxxx legacy.so
"$bin" --rename-dynamic-symbols map --output flags.so input.so
python3 - <<'PY'
from pathlib import Path
from struct import unpack_from

def lookup_all(file, names):
    blob = Path(file).read_bytes()
    assert blob[:6] == b'\x7fELF\x02\x01'
    off, = unpack_from('<Q', blob, 40)
    stride, count = unpack_from('<HH', blob, 58)
    sections = [unpack_from('<IIQQQQIIQQ', blob, off+i*stride) for i in range(count)]
    table, = [s for s in sections if s[1] == 5]  # SHT_HASH
    symbols = sections[table[6]]
    assert symbols[1] == 11
    strings = sections[symbols[6]]
    nb, nc = unpack_from('<II', blob, table[4])
    buckets = unpack_from(f'<{nb}I', blob, table[4]+8)
    chain = unpack_from(f'<{nc}I', blob, table[4]+8+4*nb)
    for name in names:
        h = 0
        for char in name.encode():
            h = (h << 4) + char
            high = h & 0xf0000000
            h = (h ^ (high >> 24)) & ~high
        j = buckets[h % nb]
        seen = set()
        while j and j not in seen:
            st_name, = unpack_from('<I', blob, symbols[4]+j*symbols[9])
            start = strings[4]+st_name
            if blob[start:blob.index(b'\0', start)] == name.encode():
                break
            seen.add(j)
            j = chain[j]
        else:
            raise AssertionError((file, name, "missing from its SysV chain"))

names = [f's{i:02}' for i in range(40)]
lookup_all('input.so', names)
for output in ('legacy.so','flags.so'):
    lookup_all(output, ['xxxxxxxxx', *names[1:]])
PY
