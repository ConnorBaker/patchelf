#!/bin/sh
set -eu
: "${LEAN:?Set LEAN to the Lean 4.29.1 compiler}"
: "${LEAN_PATH:?Set LEAN_PATH to the immutable cb0cfbd6 product library and its Cli dependency}"
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src"/*.lean "$tmp/"
cd "$tmp"
export LEAN_PATH=".:$LEAN_PATH"
for mod in RangeAux LargePublic DemandPublic; do
  "$LEAN" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
for impl in prior folded; do
  "$LEAN" -DwarningAsError=true --run MaxCaller.lean 1024 "$impl"
done
"$LEAN" -DwarningAsError=true --run MaxCaller.lean 65535 folded
if "$LEAN" -DwarningAsError=true --run MaxCaller.lean 65535 prior >old.out 2>&1; then
  echo 'prior completed at this interpreter stack size'
else
  grep -m1 'deep recursion was detected' old.out
fi
