#!/bin/sh
set -eu
: "${SDK:?set SDK to Lean 4.29.1 installation}"
: "${PROJECT:?set PROJECT to the built production lean directory}"
d=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$PROJECT/.lake/build/lib/lean:$PROJECT/.lake/packages/Cli/.lake/build/lib/lean"
compile() { "$SDK/bin/lean" -j1 -DwarningAsError=true -DmaxHeartbeats=200000 "$@"; }
(cd "$d/.." && compile -o "$tmp/Insertion.olean" Insertion.lean)
cd "$d"
for m in FiniteValidation ZeroGeometry Intervals Publication ObserveGeometry; do
  compile -o "$tmp/$m.olean" "$m.lean"
done
compile AuditGeometry.lean
if [ "$#" -ne 0 ]; then python3 cases.py "$SDK/bin/lean" "$@"; fi
