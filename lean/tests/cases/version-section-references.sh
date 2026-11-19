#!/bin/sh -e
# Read each version address from PT_DYNAMIC and resolve it through PT_LOAD.
cd "$(dirname "$0")/.."
work=scratch/version-section-references
mkdir -p "$work"
cat > "$work/main.c" <<'C'
#include <stdio.h>
int exported_api(void) { return 42; }
int main(void) { printf("%d", exported_api()); return 0; }
C
echo 'MYAPP_1.0 { global: exported_api; local: *; };' > "$work/main.map"
"${CC:-cc}" -O0 -no-pie -fno-pie -rdynamic -Wl,--version-script="$work/main.map" \
    -o "$work/input" "$work/main.c"
cp "$work/input" "$work/output"
"$PATCHELF_BIN" set-rpath "/lib/$(printf '%0200d' 0 | tr 0 r)" "$work/output"

cp "$work/output" "$work/short"
"$PATCHELF_BIN" set-rpath /lib/z "$work/short"

python3 - "$work/input" "$work/output" "$work/short" <<'PY'
from pathlib import Path
from struct import unpack_from
import sys

# ELF64 little-endian is the production port's supported wire format.
def observe(path):
    data = Path(path).read_bytes()
    assert data[:6] == b'\x7fELF\x02\x01'
    phoff, shoff = unpack_from('<QQ', data, 32)
    phsize, phnum, shsize, shnum = unpack_from('<HHHH', data, 54)
    programs = [unpack_from('<IIQQQQQQ', data, phoff + i*phsize) for i in range(phnum)]
    sections = [unpack_from('<IIQQQQIIQQ', data, shoff + i*shsize) for i in range(shnum)]
    dynamic, = [row for row in programs if row[0] == 2]
    entries = []
    for start in range(dynamic[2], dynamic[2] + dynamic[5], 16):
        tag, value = unpack_from('<qQ', data, start)
        if tag == 0:
            break
        entries.append((tag, value))
    definitions = 0x6ffffffc, 0x6ffffffd
    needs = 0x6ffffffe, 0x6ffffffe
    symbols = 0x6ffffff0, 0x6fffffff
    addresses, contents = {}, {}
    for tag, kind in (definitions, needs, symbols):
        address, = [value for key, value in entries if key == tag]
        section, = [row for row in sections if row[1] == kind and row[2] & 2]
        assert address == section[3], (path, hex(tag), hex(address), hex(section[3]))
        offset, size = section[4:6]
        mappings = {p[2] + address - p[3] for p in programs if p[0] == 1 and
                    p[3] <= address and address + size <= p[3] + p[5]}
        assert mappings == {offset}, (path, hex(tag), mappings, offset)
        addresses[tag] = address
        contents[tag] = data[offset:offset + size]
    counts = [(tag, value) for tag, value in entries if tag in (0x6ffffffd, 0x6fffffff)]
    return addresses, contents, counts

old, contents, counts = observe(sys.argv[1])
new, retained, new_counts = observe(sys.argv[2])
assert contents == retained and counts == new_counts, "version records or counts changed"
short, same, short_counts = observe(sys.argv[3])
assert contents == same and counts == short_counts
if old[0x6ffffffc] == new[0x6ffffffc]:
    print("linker layout did not relocate the version definitions", file=sys.stderr)
    sys.exit(77)
PY

[ "$("$work/output")" = 42 ]
[ "$("$work/short")" = 42 ]
