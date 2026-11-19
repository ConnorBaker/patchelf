#!/bin/sh
set -eu
if [ "$#" -ne 2 ]; then
    echo 'usage: verify.sh LEAN_4_29_1_SDK BUILT_PRODUCTION_LEAN_PROJECT' >&2
    exit 2
fi
sdk=$(realpath "$1")
project=$(realpath "$2")
here=$(dirname "$(realpath "$0")")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$project/.lake/build/lib/lean:$project/.lake/packages/Cli/.lake/build/lib/lean"
cd "$here"
"$sdk/bin/lean" --version
sha256sum Compact.lean "$project/Patchelf/CLI/Maps.lean" "$project/.lake/build/lib/lean/Patchelf/CLI/Maps.olean"
"$sdk/bin/lean" -DwarningAsError=true -DmaxHeartbeats=200000 -j1 -o "$out/Compact.olean" Compact.lean
