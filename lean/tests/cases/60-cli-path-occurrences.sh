#!/bin/sh
# Upstream operates on elected occurrences. A surviving second RPATH may
# become the one its next --print-rpath observes after a tag conversion.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
printf '#include <stdio.h>\nint value(void) { return puts("versioned"); }\n' > library.c
"${CC:-cc}" -shared -fPIC -Wl,-rpath,/selected-long,-soname,/earlier -o library.so library.c
python3 - "$PATCHELF_BIN" <<'PY'
import os
import pathlib
import struct
import subprocess
import sys

def dynamic(blob):
    assert blob[:6] == b'\x7fELF\x02\x01'
    base, = struct.unpack_from('<Q', blob, 40)
    stride, count, _ = struct.unpack_from('<HHH', blob, 58)
    sections = [struct.unpack_from('<IIQQQQIIQQ', blob, base+stride*i) for i in range(count)]
    table = next(row for row in sections if row[1] == 6)
    strings = sections[table[6]]
    pool = blob[strings[4]:strings[4]+strings[5]]
    rows = []
    for pos in range(table[4], table[4]+table[5], 16):
        tag, val = struct.unpack_from('<QQ', blob, pos)
        if not tag:
            return rows, pool, pos, table[4]+table[5]
        rows.append((tag, val, pos))
    raise ValueError('unterminated DYNAMIC')

def names(blob):
    rows, pool, _, _ = dynamic(blob)
    return [(t, pool[v:].split(b'\x00', 1)[0].decode()) for t, v, _ in rows if t in (15, 29)]

src = bytearray(pathlib.Path('library.so').read_bytes())
rows, _, term, end = dynamic(src)
assert term + 32 <= end
earlier = next(v for t, v, _ in rows if t == 14)
selected, pos = next((v,p) for t,v,p in rows if t == 29)

def run(source, args, expect):
    pathlib.Path('input').write_bytes(source)
    subprocess.run([sys.argv[1], *args, '--output', 'out', 'input'], check=True)
    assert names(pathlib.Path('out').read_bytes()) == expect, (args, names(pathlib.Path('out').read_bytes()))
    chosen = next((s for t,s in reversed(expect) if t == 29), expect[-1][1] if expect else '')
    assert subprocess.check_output([sys.argv[1], '--print-rpath', 'out']) == (chosen+'\n').encode()

struct.pack_into('<QQ', src, term, 15, earlier)
long = '/'+'b'*80
run(src, ['--set-rpath','/s'], [(29,'/s'),(15,'/earlier')])
run(src, ['--set-rpath',long], [(29,long),(15,long)])
run(src, ['--force-rpath','--set-rpath','/s'], [(15,'/s'),(15,'/earlier')])
run(src, ['--force-rpath','--set-rpath','/selected-long'], [(15,'/selected-long'),(15,'/earlier')])
run(src, ['--set-soname','changed','--force-rpath','--set-rpath','/s','--add-debug-tag','--no-default-lib'],
    [(15,'/s'),(15,'/earlier')])
run(src, ['--remove-rpath'], [])

# Two RUNPATH occurrences: update only the last. Its old text also supplies
# SONAME, so replacement must preserve the original pool's referenced bytes.
struct.pack_into('<QQ', src, term, 29, earlier)
run(src, ['--set-rpath','/s'], [(29,'/selected-long'),(29,'/s')])
run(src, ['--add-rpath','more'], [(29,'/selected-long'),(29,'/earlier:more')])

# When RPATH also references the selected string, a short replacement updates
# both elected values through a new reference.
struct.pack_into('<QQ', src, term, 15, selected)
run(src, ['--set-rpath','/s'], [(29,'/s'),(15,'/s')])

# A different symbol starting inside the selected name ends at its same NUL.
# The upstream shared-string branch also updates the distinct elected RPATH.
struct.pack_into('<QQ', src, term, 15, earlier)
symsrc = bytearray(src)
shoff, = struct.unpack_from('<Q', symsrc, 40)
stride, count = struct.unpack_from('<HH', symsrc, 58)
sections = [struct.unpack_from('<IIQQQQIIQQ', symsrc, shoff+stride*i) for i in range(count)]
sym = next(row for row in sections if row[1] == 11)
struct.pack_into('<I', symsrc, sym[4]+24, selected+1)
run(symsrc, ['--set-rpath','/s'], [(29,'/s'),(15,'/s')])

# An inactive physical DYNAMIC slot is still visited for sharing, although
# the command's path selection is terminated by the intervening DT_NULL.
assert term+48 <= end
hidden = bytearray(src)
struct.pack_into('<QQ', hidden, term+32, 1, selected+1)
run(hidden, ['--set-rpath','/s'], [(29,'/s'),(15,'/s')])

# A version-only alias must protect its bytes, but 2b4b49d's copied STRTAB
# header means it does not take the secondary-RPATH update branch.
versrc = bytearray(src)
need = next(row for row in sections if row[1] == 0x6ffffffe)
struct.pack_into('<I', versrc, need[4]+4, selected+1)
run(versrc, ['--set-rpath','/s'], [(29,'/s'),(15,'/earlier')])
outblob = pathlib.Path('out').read_bytes()
base, = struct.unpack_from('<Q', outblob, 40)
stride, count = struct.unpack_from('<HH', outblob, 58)
outsecs = [struct.unpack_from('<IIQQQQIIQQ', outblob, base+stride*i) for i in range(count)]
outneed = next(row for row in outsecs if row[1] == 0x6ffffffe)
strings = outsecs[outneed[6]]
offset, = struct.unpack_from('<I', outblob, outneed[4]+4)
expected = b's' if os.environ.get('PATCHELF_EXPECT_NATIVE_VERSION_ALIAS') == '1' else b'selected-long'
assert outblob[strings[4]+offset:].split(b'\0',1)[0] == expected
PY
