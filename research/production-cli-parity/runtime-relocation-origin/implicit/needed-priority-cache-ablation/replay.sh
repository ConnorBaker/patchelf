#!/usr/bin/env bash
set -eu
pkg=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
repo=$(realpath "$2")
up=$(realpath "$3")
[[ $(git -C "$repo" rev-parse HEAD) == 136f2c8e461b22a8275034195a53af0cce08396a ]]
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
gzip -cd "$pkg/../earlier-swap-refusal/cases/count-one.gz" > count-one
python3 "$pkg/make.py" count-one
export LEAN_PATH="$up:$repo/lean/.lake/build/lib/lean:$repo/lean/.lake/packages/Cli/.lake/build/lib/lean"
cp "$pkg/StoredCache.lean" .
"$lean" -j1 -DwarningAsError=true -o StoredCache.olean StoredCache.lean
cp "$pkg/NoteSelection.lean" .
"$lean" -j1 -DwarningAsError=true -o NoteSelection.olean NoteSelection.lean
cases=(verneed-pointer versym-pointer slack-5a0 slack-5b8 slack-5d0)
"$lean" -j1 -DwarningAsError=true --run "$pkg/FrameAblation.lean" "${cases[@]}" > geometry
diff -u "$pkg/geometry.txt" geometry
"$lean" -j1 -DwarningAsError=true --run "$pkg/WordChange.lean" "${cases[@]:0:4}" > repair
diff -u "$pkg/repair.txt" repair
"$lean" -j1 -DwarningAsError=true "$pkg/PublicCheck.lean" > public
diff -u "$pkg/public.txt" public
