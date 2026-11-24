#!/bin/sh
set -eu
here=$(dirname "$(realpath "$0")")
repo=$(git -C "$here" rev-parse --show-toplevel)
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
git -C "$repo" archive 457689ba3da30affd8bfd69c326f28e859d7c796 editor | tar -C "$tmp" -xf -
# The comparison helper reads the pinned C++ upstream source with git show.
ln -s "$(git -C "$repo" rev-parse --absolute-git-dir)" "$tmp/.git"
cd "$tmp"
patch --fuzz=0 -s -p1 -i "$here/direct.patch"
cp "$here/File.lean" editor/proofs/
case "${1:-visible}" in
visible) patch --fuzz=0 -s -p1 -i "$here/visible.patch"
         patch --fuzz=0 -s editor/proofs/File.lean "$here/visible-proof.patch"
         expected=ce952e43fe4c75af018b46ed46a4151b9a4748c821ecddbd1f75e96b36dceaeb ;;
nominal) expected=77974f0fbc9c1d0d60d88cdb6a96f44629c02b2664505ed24736269001ed35ae ;;
*) exit 2 ;;
esac
patch --fuzz=0 -s -p1 -i "$here/diagnostics.patch"
cd editor
lake build patchelf
printf '%s  %s\n' "$expected" .lake/build/bin/patchelf | sha256sum -c -
./proofs/check
cd proofs
lake env lean -DwarningAsError=true -DmaxHeartbeats=1500000 -o .lake/build/lib/lean/File.olean File.lean
lake env leanchecker --fresh File
cd "$tmp"
python3 -B "$here/cases.py" editor "$tmp/result.json" "checked=$tmp/editor/.lake/build/bin/patchelf"
