#!/bin/sh -e
# CLI: --set-rpath on a binary that needs the `relocatePht` sub-case
# (ROADMAP §3.5a follow-up).  Covers the full BSS-heavy class:
#
# Coreutils `ls`:
#   * Last PT_LOAD has filesz=0xcbbc / memsz=0xa3de8 (~600 KB BSS).
#     `canExtendLastPtLoad` rejects.
#   * Phdr table is packed tight against `.note.gnu.build-id`
#     (phdrs at [0x40, 0x350), section 1 at 0x350).
#     `canAddFreshPtLoad` rejects (no in-place room for one more phdr).
#   * Growing the PHT must leave the complete table visible to both the
#     file reader and the loader using the base of the file-zero LOAD.
#
# Pre-§3.5a-relocatePht: `set-rpath` on `ls` exits 5 (validator
# rejects the `layoutForEncoding` fallback's non-loadable bytes).
# Post: `set-rpath` exits 0; modified binary runs.

cd "$(dirname "$0")/.."

: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"

FIXTURE="${PATCHELF_TEST_LS:-/tmp/lean-pe-fixtures/ls}"
if [ ! -f "$FIXTURE" ]; then
  echo "SKIP: fixture $FIXTURE not present" >&2
  exit 77
fi

SCRATCH="scratch/54-cli-set-rpath-relocate-pht"
mkdir -p "$SCRATCH"
# Coreutils dispatches by argv[0]; copy as `ls` so basename is right.
cp "$FIXTURE" "$SCRATCH/ls"
chmod u+w "$SCRATCH/ls"

# A foreign-architecture executable may need a user-mode emulator. First
# verify that the original fixture and its loader work in this environment.
run_ls() {
  if [ -n "${PATCHELF_TEST_LS_RUNNER:-}" ]; then
    "$PATCHELF_TEST_LS_RUNNER" "$SCRATCH/ls" "$@"
  else
    "$SCRATCH/ls" "$@"
  fi
}
chmod u+x "$SCRATCH/ls"
if ! run_ls --version >"$SCRATCH/before.out" 2>&1; then
  echo "SKIP: original ls cannot run with the configured loader/runner" >&2
  cat "$SCRATCH/before.out" >&2
  exit 77
fi

# Keep the original dependencies available after replacing the search path.
original_rpath=$("$PATCHELF_BIN" print-rpath "$SCRATCH/ls")
if [ -n "$original_rpath" ]; then
  LD_LIBRARY_PATH="${LD_LIBRARY_PATH:+${LD_LIBRARY_PATH}:}$original_rpath"
  export LD_LIBRARY_PATH
fi

# Set a new rpath.  Must exit 0 (validator-accepted output).
if ! "$PATCHELF_BIN" set-rpath /new/rpath "$SCRATCH/ls" >"$SCRATCH/setrpath.out" 2>&1; then
  echo "FAIL: set-rpath on relocatePht-class binary did not exit 0" >&2
  cat "$SCRATCH/setrpath.out" >&2
  exit 1
fi

# Output's phnum should be 15 (original 14 + 1 fresh PT_LOAD).
after_phnum=$(LANG=C.UTF-8 od -An -j 56 -N 2 -tu2 --endian=little "$SCRATCH/ls" | tr -d ' ')
if [ "$after_phnum" != "15" ]; then
  echo "FAIL: post-op phnum was '$after_phnum', expected 15 (fresh PT_LOAD)" >&2
  exit 1
fi

# This fixture needs a relocated PHT, but a readable page tail can be
# sufficient. Check its actual relation to the loader's file-zero mapping.
python3 - "$FIXTURE" "$SCRATCH/ls" <<'PY_PHT'
from pathlib import Path
import struct
import sys

source, output = (Path(arg).read_bytes() for arg in sys.argv[1:])
offset, = struct.unpack_from("<Q", output, 32)
old_offset, = struct.unpack_from("<Q", source, 32)
stride, count = struct.unpack_from("<HH", output, 54)
length = stride * count
if offset == old_offset or stride != 56 or offset + length > len(output):
    sys.exit("FAIL: expected a relocated, complete ELF64 program table")
rows = list(struct.iter_unpack("<II6Q", output[offset:offset + length]))
phdr = [row for row in rows if row[0] == 6]
if len(phdr) != 1:
    sys.exit("FAIL: expected one PT_PHDR")
_, _, file_offset, address, _, file_size, memory_size, _ = phdr[0]
if (file_offset, file_size, memory_size) != (offset, length, length):
    sys.exit("FAIL: PT_PHDR does not describe the complete emitted program table")
loads = [(flags, off, va, size) for kind, flags, off, va, _, size, _, _ in rows if kind == 1]
file_zero = next((va for _, off, va, size in loads if off == 0 and size), None)
if file_zero is None or address != file_zero + offset:
    sys.exit("FAIL: PT_PHDR address disagrees with the file-zero LOAD and e_phoff")
if not any(flags & 4 and off <= offset and offset + length <= off + size
           and address == va + offset - off for flags, off, va, size in loads):
    sys.exit("FAIL: no readable LOAD maps the complete table at the PT_PHDR address")
PY_PHT

# Reparse must succeed.
if ! "$PATCHELF_BIN" parse "$SCRATCH/ls" >"$SCRATCH/parse.out" 2>&1; then
  echo "FAIL: post-op reparse failed" >&2
  cat "$SCRATCH/parse.out" >&2
  exit 1
fi

# rpath should resolve to the new value.
after=$("$PATCHELF_BIN" print-rpath "$SCRATCH/ls")
if [ "$after" != "/new/rpath" ]; then
  echo "FAIL: post-op rpath was '$after', expected '/new/rpath'" >&2
  exit 1
fi

# Even a loader assertion can exit 127. Require the actual coreutils
# program to start, finish, and identify itself as it did before the edit.
if ! run_ls --version >"$SCRATCH/after.out" 2>"$SCRATCH/run.err"; then
  echo "FAIL: modified ls could not run with its original dependencies" >&2
  cat "$SCRATCH/run.err" >&2
  exit 1
fi
if ! cmp -s "$SCRATCH/before.out" "$SCRATCH/after.out"; then
  echo "FAIL: modified ls --version output changed" >&2
  exit 1
fi

echo "PASS: --set-rpath on relocatePht-class binary used the relocate sub-case"
