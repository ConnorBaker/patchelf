#!/bin/sh -eu
# GNU strip may repack the program headers immediately after the ELF header.
# The dynamic loader must still read the hash table and the other linked data.
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
case $(uname -sm) in "Linux aarch64"|"Linux x86_64") ;; *) exit 77 ;; esac
command -v "${CC:-cc}" >/dev/null && command -v "${STRIP:-strip}" >/dev/null && command -v python3 >/dev/null || exit 77
mkdir -p scratch/62-strip-growing-pool
cd scratch/62-strip-growing-pool
cat > main.c <<'SRC'
static volatile unsigned char arena[1 << 24];
int main(void) {
    arena[sizeof arena - 1] = 46;
    return arena[sizeof arena - 1];
}
SRC
check_exec() {
  rc=0
  "./$1" || rc=$?
  test "$rc" = 46
}
check_layout() {
  layout=$1
  "${CC:-cc}" -no-pie "-Wl,-z,$layout,-z,max-page-size=4096,-rpath,/a,--hash-style=gnu" main.c -o original
  check_exec original
  for page in 8192 65536; do
  path=$(printf '%0800d' 0)
  "$PATCHELF_BIN" --page-size "$page" --set-rpath "$path" --output first original
  check_exec first
  "${STRIP:-strip}" -o stripped first
  test "$("$PATCHELF_BIN" --print-rpath stripped)" = "$path"
  check_exec stripped
  if test "$page" = 8192; then path=$(printf '%01600d' 0); else path=$(printf '%016000d' 0); fi
  "$PATCHELF_BIN" --set-rpath "$path" --output second stripped
  test "$("$PATCHELF_BIN" --print-rpath second)" = "$path"
  check_exec second
  python3 - <<'PY'
from pathlib import Path
import struct
for stage in ('original', 'first', 'stripped', 'second'):
    data = Path(stage).read_bytes()
    phoff, shoff = struct.unpack_from('<QQ', data, 32)
    ps, pn, ss, sn = struct.unpack_from('<4H', data, 54)
    ph = [struct.unpack_from('<II6Q', data, phoff+i*ps) for i in range(pn)]
    sh = [struct.unpack_from('<II4QII2Q', data, shoff+i*ss) for i in range(sn)]
    dynamic, = [p for p in ph if p[0] == 2]
    entries = struct.iter_unpack('<QQ', data[dynamic[2]:dynamic[2]+dynamic[5]])
    gnu_hash, = [value for tag, value in entries if tag == 0x6ffffef5]
    section, = [s for s in sh if s[1] == 0x6ffffff6]
    owner, = [p for p in ph if p[0] == 1 and p[3] <= gnu_hash and
              gnu_hash + section[5] <= p[3]+p[5]]
    assert gnu_hash == section[3] and owner[2] + gnu_hash - owner[3] == section[4], stage
PY
done
}
check_layout separate-code
check_layout noseparate-code
