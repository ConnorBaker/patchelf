#!/usr/bin/env bash
set -eu
# LEAN is the pinned 4.29.1 executable; PROJECT is the already built joint lean/ directory.
lean=$(realpath "$1")
product=$(realpath "$2")
here=$(cd "$(dirname "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
export LEAN_PATH="$stage:$product/.lake/build/lib/lean:$product/.lake/packages/Cli/.lake/build/lib/lean"
cd "$here"
for mod in Prefix Joined; do
  "$lean" -DwarningAsError=true -DmaxHeartbeats=200000 -o "$stage/$mod.olean" "$mod.lean"
done
"$lean" Audit.lean
