#!/bin/sh
set -eu
if [ "$#" -ne 2 ]; then
    echo "usage: verify-reparse.sh LEAN_4_29_1_SDK PRODUCTION_LEAN_PROJECT" >&2
    exit 2
fi
sdk=$(realpath "$1")
project=$(realpath "$2")
cd "$(dirname "$(realpath "$0")")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$project/.lake/build/lib/lean:$project/.lake/packages/Cli/.lake/build/lib/lean"
"$sdk/bin/lean" --version
(cd "$project" && sha256sum Patchelf/CLI/Flags.lean .lake/build/lib/lean/Patchelf/CLI/Flags.olean Patchelf/Elf/PathProgramReads.lean .lake/build/lib/lean/Patchelf/Elf/PathProgramReads.olean)
for m in Compact Bound Dispatch Reparse Restore Selected ObservePublication ReparseAudit; do
    sha256sum "$m.lean"
    "$sdk/bin/lean" -DwarningAsError=true -DmaxHeartbeats=200000 -j1 -o "$out/$m.olean" "$m.lean"
done
