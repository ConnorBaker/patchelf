#!/bin/sh -eu
# A loaded symbol name can share the last component of the old RUNPATH.
[ "$(uname -s)-$(uname -m)" = Linux-aarch64 ] || exit 77
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
work=scratch/runpath-export
mkdir -p "$work"
old=/long/available/original/path

cat > "$work/export.s" <<'ASM'
.section .data.rel.ro,"aw"
.balign 8
.zero 96
.text
.globl path
.type path,%function
path:
    mov w0,#42
    ret
.section .note.GNU-stack,"",%progbits
ASM
as "$work/export.s" -o "$work/export.o"

call_path() {
    python3 - "$1" <<'PY'
from ctypes import CDLL, c_int
from pathlib import Path
import sys

path = CDLL(str(Path(sys.argv[1]).resolve())).path
path.argtypes = []
path.restype = c_int
assert path() == 42, sys.argv[1]
PY
}

for style in gnu sysv; do
    base="$work/$style"
    ld -shared "--hash-style=$style" -soname stub -rpath "$old" \
        "$work/export.o" -o "$base.so"
    python3 fixtures/runpath-export.py "$base" "$old"
    for view in same split; do
        src="$base-$view.so"
        call_path "$src"
        [ "$("$PATCHELF_BIN" --print-rpath "$src")" = "$old" ]
        "$PATCHELF_BIN" --set-rpath /new --output "$src.set" "$src"
        "$PATCHELF_BIN" --shrink-rpath --output "$src.shrink" "$src"
        [ "$("$PATCHELF_BIN" --print-rpath "$src.set")" = /new ]
        shrunk=$("$PATCHELF_BIN" --print-rpath "$src.shrink")
        [ -z "$shrunk" ]
        call_path "$src.set"
        call_path "$src.shrink"
    done
done
