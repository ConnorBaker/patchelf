#!/bin/sh
set -eu
if [ "$#" -ne 4 ]; then
  echo 'usage: verify-pool.sh BUILT_LEAN_PROJECT SOURCE REQUEST EMPTY_RESULTS_DIRECTORY' >&2
  exit 2
fi
project=$(realpath "$1")
src=$(realpath "$2")
results=$(realpath "$4")
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
"$here/replay.sh" "$project" "$src" "$3" "$results"
cd "$project"
lake env sh -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for mod in PoolRead PoolStage; do
    lean -DwarningAsError=true -DmaxHeartbeats=200000 --root="$2" -o "$1/$mod.olean" "$2/$mod.lean"
  done
  lean -DwarningAsError=true -DmaxHeartbeats=200000 "$2/PoolAudit.lean"
  lean -DwarningAsError=true -DmaxHeartbeats=200000 --run "$2/PoolStage.lean" "$3" "$4" "$1/output"
' sh "$results" "$here" "$src" "$3"
