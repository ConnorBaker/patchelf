#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
: "${LEAN:?set LEAN to Lean 4.29.1}" "${LEAN_PATH:?supply production and Cli build library roots}"
case "$1" in /*) out=$1 ;; *) out="$PWD/$1";; esac
mkdir -p "$out"
cp "$here/../cached-needed-dispatch/SourceCacheModel.lean" "$here/EncodeCache.lean" "$here/Encoded.lean" "$out/"
export LEAN_PATH="$out:$LEAN_PATH"
cd "$out"
for mod in SourceCacheModel EncodeCache Encoded; do
  "$LEAN" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
