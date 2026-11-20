#!/usr/bin/env bash
set -eu
# Arguments: Lean executable, built production lean directory.
lean=$(realpath "$1")
product=$(realpath "$2")
here=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$product/.lake/build/lib/lean:$product/.lake/packages/Cli/.lake/build/lib/lean"
cd "$here"
for m in CountedPath ActualRole Controls CostAblation; do
  "$lean" -DmaxHeartbeats=200000 -DwarningAsError=true -o "$build/$m.olean" "$m.lean"
done
printf '%s\n' 'import Controls' 'import CostAblation' \
 '#print axioms Patchelf.Elf.CountedPath.lookup_stored' \
 '#print axioms Patchelf.Elf.CountedPath.requested_lookup' \
 '#print axioms Patchelf.Elf.CountedPath.actual_row' \
 '#print axioms Patchelf.Elf.CountedPath.single_goal' \
 '#print axioms Patchelf.Elf.CountedPath.append_lookup' > "$build/Audit.lean"
"$lean" "$build/Audit.lean"
