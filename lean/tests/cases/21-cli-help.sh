#!/bin/sh -e
# Top-level help explains the flag interface and leads to registered subcommands.
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
SCRATCH="scratch/21-cli-help"
mkdir -p "$SCRATCH"

"$PATCHELF_BIN" --help >"$SCRATCH/help" 2>&1
"$PATCHELF_BIN" -h >"$SCRATCH/h" 2>&1
cmp "$SCRATCH/help" "$SCRATCH/h"
for flag in --set-rpath --add-rpath --print-needed --output; do
  grep -q -- "$flag" "$SCRATCH/help"
done
grep -q 'patchelf help' "$SCRATCH/help"

"$PATCHELF_BIN" help >"$SCRATCH/subcommands" 2>&1
for sub in set-rpath add-rpath shrink-rpath print-execstack print-os-abi set-soname add-needed validate; do
  grep -q -- "$sub" "$SCRATCH/subcommands"
done
