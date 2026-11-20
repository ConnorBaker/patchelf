#!/usr/bin/env bash
set -eu
# Arguments: Lean bin directory, built product lean directory, new output directory, original fixture directory.
sdk=$(realpath "$1")
product=$(realpath "$2")
out=$(realpath -m "$3")
inputs=$(realpath "$4")
here=$(cd "$(dirname "$0")" && pwd)
test "$(git -C "$product" rev-parse HEAD:lean)" = 257eb2d8a052c71d14a85ec0d5030f349e1e8fe0
mkdir "$out"
export LEAN_PATH="$out:$product/.lake/build/lib/lean:$product/.lake/packages/Cli/.lake/build/lib/lean"
cd "$here"
opts=(-j1 -DwarningAsError=true -DmaxHeartbeats=200000)
for m in MipsRowScan MipsRowField MipsRowPrefix MipsRowWitness PrimaryIdentity PrimaryTrial Audit; do
    "$sdk/lean" "${opts[@]}" -o "$out/$m.olean" "$m.lean"
done
"$sdk/lean" "${opts[@]}" --run PrimaryTrial.lean "$inputs/required.in" "$inputs/also-suffix.in"
python3 replay-witness.py "$sdk/lean" "$inputs"
