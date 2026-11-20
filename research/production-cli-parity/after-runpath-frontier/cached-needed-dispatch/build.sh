#!/bin/sh
# Supply the 4.29.1 Lean and the lib roots of the production build and Cli.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
: "${LEAN:?set LEAN to Lean 4.29.1}"
: "${LEAN_PATH:?set LEAN_PATH to the exact production Lake lib/lean and Cli lib/lean}"
case "$1" in
  /*) dest=$1 ;;
  *) dest="$PWD/$1" ;;
esac
mkdir -p "$dest"
export LEAN_PATH="$dest:$LEAN_PATH"
for mod in CacheRoom CachedFlag Elected CacheWitness SourceCacheModel ModelRead; do
  cp "$here/$mod.lean" "$dest/"
  (cd "$dest" && "$LEAN" -DwarningAsError=true -o "$mod.olean" "$mod.lean")
done
