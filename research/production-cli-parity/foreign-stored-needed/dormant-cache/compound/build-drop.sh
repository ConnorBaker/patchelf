#!/usr/bin/env bash
set -eu
: "${PROD:?}" "${BENCH_DIR:?}"
source_dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
mkdir -p "$BENCH_DIR"
cp "$source_dir/Drop.lean" "$BENCH_DIR/Drop.lean"
srcpath=$(cd "$PROD/lean" && lake env printenv LEAN_PATH)
export LEAN_PATH="$srcpath"
cd "$BENCH_DIR"
lean -DwarningAsError=true -c Drop.c Drop.lean
shopt -s globstar nullglob
leanc -O3 -o drop Drop.c "$PROD"/lean/.lake/build/ir/Patchelf/Elf/**/*.c.o.export "$PROD"/lean/.lake/build/lib/libpatchelf_posix.a
