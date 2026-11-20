#!/bin/bash
set -eu
lean=$1; product=$(cd "$2" && pwd); source=$(cd "$3" && pwd); out=$4
shift 4
test ! -e "$out"
mkdir -p "$out/imports" "$out/outputs"
out=$(cd "$out" && pwd)
export LEAN_PATH="$out/imports:$product/.lake/build/lib/lean:$product/.lake/packages/Cli/.lake/build/lib/lean"
for m in Orig Reached OldOrigin Capture Upper Joined OldSource OldQualify OldFlags OldFrame; do
  (cd "$source"; "$lean" -DwarningAsError=true -o "$out/imports/$m.olean" "$m.lean") > "$out/$m.log" 2>&1
done
(cd "$source"; "$lean" -DwarningAsError=true --run OldWitness.lean "$out/outputs" "$@") > "$out/witness.log" 2>&1
cat "$out/witness.log"
