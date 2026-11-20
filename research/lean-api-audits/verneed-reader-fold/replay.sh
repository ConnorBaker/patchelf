#!/bin/sh
set -eu
: "${LEAN:?Set LEAN to the pinned 4.29.1 compiler}"
: "${LEAN_PATH:?Set LEAN_PATH to a coherent e24c66fc compiled production tree and its Cli dependency}"
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src"/*.lean "$tmp/"
cd "$tmp"
export LEAN_PATH=".:$LEAN_PATH"
for mod in RoleProof Collect Public Inline WP; do
  "$LEAN" -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
"$LEAN" -DwarningAsError=true --run Bench.lean "${1:-/usr/bin/true}"
