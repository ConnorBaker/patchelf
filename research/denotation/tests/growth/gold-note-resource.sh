#!/usr/bin/env bash
# Pass the pinned Lean SDK executable and the selected 7f72072a baseline.
# LEAN_PATH supplies the editor, theory and Batteries facets for 1baec330.
set -eu
lean=$(realpath "$1")
baseline=$(realpath "$2")
here=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
rev=a7fbb6b4f842aef5e3683edea0ab5cff29cf6d34
mods=(ResidualPlan DedicatedReads LoadRoster CarrierHeader DedicatedDirectory DedicatedViews DedicatedCarriers)
for m in "${mods[@]}"; do git -C "$repo" show "$rev:research/production-resolution-cache/$m.lean" >"$m.lean"; done
git -C "$repo" show "$rev:theory/tests/AdditionSource.lean" >Public.lean
patch -s -p1 <"$here/gold-note-resource.patch"
cp "$here/GoldNoteGeometry.lean" .
for m in "${mods[@]}" GoldNoteGeometry; do "$lean" -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"; done
git -C "$repo" show 2b4b49d36b62690860414dd127f567be4f1f3208:tests/property-rewrite.sh >property-rewrite.sh
env -u LD_PRELOAD -u LD_LIBRARY_PATH PATH=/usr/bin:/bin LC_ALL=C TMPDIR="$work" SEED=2085591 ITERS=10 PATCHELF="$baseline" sh -e property-rewrite.sh >seed.log 2>&1 || :
grep -F 'FAIL case 11: patchelf failed: --add-rpath' seed.log
case_dir=property-fail-2085591-11
arg=$(sed -n '1s/^--add-rpath //p' "$case_dir/ops.log")
"$lean" -j1 -DwarningAsError=true --run Public.lean --append "$case_dir/app" "$arg"
