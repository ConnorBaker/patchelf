#!/bin/sh -eu
# Renaming grows a section past its LOAD, despite ample space before the next
# section. Its file and virtual addresses have to keep the same translation.
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
case $(uname -sm) in "Linux aarch64"|"Linux x86_64") ;; *) exit 77 ;; esac
command -v "${CC:-cc}" >/dev/null && command -v python3 >/dev/null || exit 77
mkdir -p scratch/61-cli-pool-load-tail
cd scratch/61-cli-pool-load-tail
cat > use.c <<'SRC'
int use(void) { return 17; }
SRC
cat > layout.ld <<'LD'
PHDRS { code PT_LOAD FILEHDR PHDRS FLAGS(5); data PT_LOAD FLAGS(6); dyn PT_DYNAMIC FLAGS(6); }
SECTIONS {
  . = SIZEOF_HEADERS;
  .text : { *(.text*) } :code
  .gnu.hash : { *(.gnu.hash) } :code
  .dynsym : { *(.dynsym) } :code
  . = ALIGN(0x10000);
  .dynamic : { *(.dynamic) } :data :dyn
  .got : { *(.got*) } :data
  .dynstr : { *(.dynstr) } :data
  .tail 0 (INFO) : ALIGN(0x1000) { BYTE(0) }
  /DISCARD/ : { *(.note*) *(.eh_frame*) *(.comment*) }
}
LD
echo 'void retained(void) {}' > retained.c
"${CC:-cc}" -shared -fPIC -nostdlib -Wl,-soname,libbefore.so retained.c -o libbefore.so
cp libbefore.so libafter-long.so
"${CC:-cc}" -shared -fPIC -nostdlib -Wl,--hash-style=gnu,--build-id=none,-s,-T,layout.ld \
  use.c -Wl,--no-as-needed -L. -lbefore -o source.so
LD_LIBRARY_PATH="$PWD${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export LD_LIBRARY_PATH
echo 'use new_use' > rename.map
"$PATCHELF_BIN" --rename-dynamic-symbols rename.map --output target.so source.so
"$PATCHELF_BIN" --replace-needed libbefore.so libafter-long.so --output replaced.so source.so
test "$("$PATCHELF_BIN" --print-needed replaced.so)" = libafter-long.so
python3 - <<'PY'
import ctypes
import struct
from pathlib import Path

def rows(data):
    off, = struct.unpack_from('<Q', data, 32)
    size, count = struct.unpack_from('<HH', data, 54)
    return [(off + i*size, struct.unpack_from('<II6Q', data, off + i*size)) for i in range(count)]

source = bytearray(Path('source.so').read_bytes())
target = Path('target.so').read_bytes()
changes = [(at, p, q) for (at,p), (_,q) in zip(rows(source), rows(target)) if p != q]
assert len(rows(source)) == len(rows(target)) and len(changes) == 1
at, old, new = changes[0]
assert old[:2] == (1,6) and old[:5] == new[:5] and old[7] == new[7]
assert old[5] == old[6] and new[5] == new[6] == old[5] + len(b'new_use\0')
assert ctypes.CDLL('./replaced.so').use() == 17
assert ctypes.CDLL('./source.so').use() == ctypes.CDLL('./target.so').new_use() == 17

# Change only the source owner's BSS. The same extension would overwrite it.
struct.pack_into('<Q', source, at+40, old[6]+16)
Path('bss.so').write_bytes(source)
PY
if "$PATCHELF_BIN" --rename-dynamic-symbols rename.map --output bss-output.so bss.so 2>bss.err; then
  # Another placement is valid if the original BSS stays zero-filled.
  python3 - <<'CHECK'
import ctypes
import struct
from pathlib import Path
data = Path('bss.so').read_bytes()
off, = struct.unpack_from('<Q', data, 32)
size, count = struct.unpack_from('<HH', data, 54)
loads = [struct.unpack_from('<II6Q', data, off+i*size) for i in range(count)]
owner, = [p for p in loads if p[:2] == (1,6)]
# The fixture exports exactly one function, at the beginning of .text.
shoff, = struct.unpack_from('<Q', data, 40)
entry, = struct.unpack_from('<Q', data, shoff + 64 + 16)
symbol = ctypes.CDLL('./bss-output.so').new_use
assert symbol() == 17
base = ctypes.cast(symbol, ctypes.c_void_p).value - entry
assert ctypes.string_at(base + owner[3] + owner[5], 16) == bytes(16)
CHECK
else
  grep -q 'outside every PT_LOAD' bss.err
fi

# One add grows two tables at independent LOAD ends. Placing the string pool
# in its original page must still leave the DYNAMIC table mapped.
cat > two-tables.ld <<'LD'
PHDRS { code PT_LOAD FILEHDR PHDRS FLAGS(5); pool PT_LOAD FLAGS(4); rw PT_LOAD FLAGS(6); dyn PT_DYNAMIC FLAGS(6); }
SECTIONS {
  . = SIZEOF_HEADERS;
  .text : { *(.text*) } :code
  .gnu.hash : { *(.gnu.hash) } :code
  .dynsym : { *(.dynsym) } :code
  .got : { *(.got*) } :code
  . = ALIGN(0x10000);
  .dynstr : { *(.dynstr) } :pool
  . = ALIGN(0x10000);
  .dynamic : { *(.dynamic) } :rw :dyn
  .tail 0 (INFO) : ALIGN(0x1000) { BYTE(0) }
  /DISCARD/ : { *(.note*) *(.eh_frame*) *(.comment*) }
}
LD
"${CC:-cc}" -shared -fPIC -nostdlib \
  -Wl,--spare-dynamic-tags=0,--hash-style=gnu,--build-id=none,-s,-T,two-tables.ld use.c -o both.so
"$PATCHELF_BIN" --add-needed libbefore.so --output both-added.so both.so
test "$("$PATCHELF_BIN" --print-needed both-added.so)" = libbefore.so
python3 -c "import ctypes; assert ctypes.CDLL('./both-added.so').use() == 17"
