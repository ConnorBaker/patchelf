#!/bin/sh
set -eu
if [ "$#" -ne 3 ]; then
  echo 'usage: verify.sh BUILT_PATCHED_PROJECT_LEAN_DIR PINNED_CPP_PATCHELF EMPTY_RESULTS_DIR' >&2
  exit 2
fi
project=$(realpath "$1")
reference=$(realpath "$2")
results=$(realpath "$3")
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
test -x "$reference" && test -d "$results" && test -z "$(ls -A -- "$results")"
cd "$project"
test "$(sha256sum Patchelf/Elf/ClassPlacement.lean | cut -d' ' -f1)" = 3571cc89c971fdc7d59b242e4a8475e96b278eebc8a55e6560ac3be2ea68c486
lake env sh -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in Insertion PoolRead; do
    lean -DwarningAsError=true -DmaxHeartbeats=200000 --root="$2/.." -o "$1/$m.olean" "$2/../$m.lean"
  done
  for m in Ordered Joined Controls; do
    lean -DwarningAsError=true -DmaxHeartbeats=200000 --root="$2" -o "$1/$m.olean" "$2/$m.lean"
  done
  lean -DwarningAsError=true -DmaxHeartbeats=200000 "$2/Audit.lean"
  lean -DwarningAsError=true --run "$2/Controls.lean"
' sh "$results" "$here"
export PATCHELF_BIN="$project/.lake/build/bin/patchelf" PATCHELF_C_BIN="$reference"
for c in 59-class-endian 60-class-path-placement 61-class-path-slot; do
  sh "tests/cases/$c.sh"
  echo "$c passed"
done
