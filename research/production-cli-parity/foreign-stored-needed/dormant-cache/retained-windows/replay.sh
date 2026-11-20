#!/bin/sh
set -eu
: "${PROD:?}"
evidence=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
build=$(mktemp -d)
for name in NoteMemoryView Word Fields Selected; do cp "$evidence/../$name.lean" "$build/"; done
for name in Activation AllWindows Retained Qualify Segment; do cp "$evidence/$name.lean" "$build/"; done
srcpath=$(cd "$PROD/lean" && lake env printenv LEAN_PATH)
cd "$build"
export LEAN_PATH="$build:$srcpath"
for name in NoteMemoryView Word Fields Selected Activation AllWindows Retained Segment; do
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
leanchecker -v NoteMemoryView Word Fields Selected Activation AllWindows Retained Segment
while [ "$#" -gt 0 ]; do
  lean -DwarningAsError=true --run Qualify.lean "$1" "$2"
  shift 2
done
