#!/bin/sh
set -eu
if [ "$#" -ne 4 ]; then
  echo 'usage: replay.sh BUILT_LEAN_PROJECT SOURCE REQUEST EMPTY_RESULTS_DIRECTORY' >&2
  exit 2
fi
project=$(realpath "$1")
src=$(realpath "$2")
text=$3
results=$(realpath "$4")
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
test -d "$results" && test -z "$(ls -A -- "$results")"
cd "$project"
lake env lean -DwarningAsError=true -DmaxHeartbeats=200000 --root="$here" -o "$results/Insertion.olean" "$here/Insertion.lean"
lake env lean -DwarningAsError=true -DmaxHeartbeats=200000 --root="$here" -o "$results/Room.olean" "$here/Room.lean"
lake env lean --run "$here/Observe.lean" "$src" "$text" "$results/output"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" exec lean --run "$2" "$3" "$4"' sh "$results" "$here/SourceRoom.lean" "$src" "$text"
sha256sum "$src" "$results/output"
