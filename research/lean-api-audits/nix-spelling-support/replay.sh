#!/usr/bin/env bash
set -euo pipefail
if (( $# != 3 && $# != 6 )); then
  echo "usage: replay.sh LEAN PRODUCT_LEAN_DIRECTORY NEW_BUILD_DIR [ELF REQUEST_FILE OUTPUT_ELF]" >&2
  exit 2
fi
lean=$(realpath "$1")
product=$(realpath "$2")
build=$(realpath -m "$3")
src=$(cd "$(dirname "$0")" && pwd)
mkdir "$build"
export LEAN_PATH="$build:$product/.lake/build/lib/lean:$product/.lake/packages/Cli/.lake/build/lib/lean"
for m in Projection FastLicense Filtered Interval Membership Slice Authority; do
  "$lean" -DwarningAsError=true -o "$build/$m.olean" "$src/$m.lean"
done
"$lean" -DwarningAsError=true --run "$src/Bench.lean"
"$lean" -DwarningAsError=true --run "$src/SlotCases.lean"
if (( $# == 6 )); then
  if test -e "$6"; then echo 'use a fresh output file' >&2; exit 2; fi
  "$lean" -DwarningAsError=true --run "$src/FilteredCaller.lean" "$4" "$5" "$6"
fi
