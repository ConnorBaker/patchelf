#!/bin/sh
set -eu
: "${PROD:?}" "${LIVE1:?}" "${SRC1:?}" "${LIVE2:?}" "${SRC2:?}"
evidence=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
build=$(mktemp -d)
for name in NoteMemoryView Word Fields Selected Activation Combined Useful Qualify; do
  cp "$evidence/$name.lean" "$build/"
done
srcpath=$(cd "$PROD/lean" && lake env printenv LEAN_PATH)
cd "$build"
export LEAN_PATH="$build:$srcpath"
for name in NoteMemoryView Word Fields Selected Activation Combined Useful; do
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
leanchecker -v NoteMemoryView Word Fields Selected Activation Combined Useful
lean -DwarningAsError=true --run Qualify.lean "$LIVE1" "$SRC1"
lean -DwarningAsError=true --run Qualify.lean "$LIVE2" "$SRC2"
