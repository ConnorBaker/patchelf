#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
editor=${1:-$root/editor}
editor=$(CDPATH= cd -- "$editor" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset LEAN_PATH
(cd "$editor" && lake build patchelf && lake -d proofs build)
deps=$(cd "$editor/proofs" && lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$deps"
cp "$here"/AssignmentChoice.lean "$here"/PublishedSet.lean "$here"/SetArea.lean "$tmp"
cd "$tmp"
for m in AssignmentChoice PublishedSet; do lean -DwarningAsError=true -o "$m.olean" "$m.lean"; done
leanchecker --fresh PublishedSet
bin=$editor/.lake/build/bin/patchelf
fixture=$root/research/compact-editor/shared-path-inventory/source-capacity/retired-extents/source-publication/fixtures.py
python3 -B "$fixture" prepare "$tmp/cases" "$bin"
check_dso() { python3 -c 'import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).foo())' "$1"; }
for width in 4 14; do
    original=$tmp/cases/original-$width.so
    out=$tmp/cases/published-$width.so
    cp "$original" "$out"
    "$bin" --set-rpath a_very_big_rpath_that_is_larger_than_original "$out"
    test "$("$bin" --print-rpath "$out")" = a_very_big_rpath_that_is_larger_than_original
    test "$(check_dso "$original")" = 2037604193
    test "$(check_dso "$out")" = 2037604193
done
SET_AREA_CASES="$tmp/cases" lean -DwarningAsError=true SetArea.lean
