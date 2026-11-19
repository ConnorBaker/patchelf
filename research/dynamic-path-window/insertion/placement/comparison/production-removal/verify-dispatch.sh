#!/bin/sh
set -eu
if [ "$#" -ne 2 ]; then
    echo 'usage: verify-dispatch.sh LEAN_4_29_1_SDK BUILT_PRODUCTION_LEAN_PROJECT' >&2
    exit 2
fi
sdk=$(realpath "$1")
project=$(realpath "$2")
cd "$(dirname "$(realpath "$0")")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$project/.lake/build/lib/lean:$project/.lake/packages/Cli/.lake/build/lib/lean"
"$sdk/bin/lean" --version
sha256sum Compact.lean Bound.lean Dispatch.lean ObserveSource.lean
(cd "$project" && sha256sum Patchelf/CLI/Flags.lean .lake/build/lib/lean/Patchelf/CLI/Flags.olean     Patchelf/Elf/Parser.lean .lake/build/lib/lean/Patchelf/Elf/Parser.olean)
for module in Compact Bound Dispatch ObserveSource; do
    "$sdk/bin/lean" -DwarningAsError=true -DmaxHeartbeats=200000 -j1 -o "$out/$module.olean" "$module.lean"
done
