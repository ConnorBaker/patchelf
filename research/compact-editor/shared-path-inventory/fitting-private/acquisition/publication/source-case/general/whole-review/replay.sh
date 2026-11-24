#!/bin/sh
set -eu
here=$(dirname "$(realpath "$0")")
pub=$(realpath "$here/../../..")
repo=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$repo" archive dddfd3e8ff7a36963247fffe8920ee9b97792136:editor > "$work/editor.tar"
mkdir "$work/editor"
tar -xf "$work/editor.tar" -C "$work/editor"
cd "$work/editor"
patch --fuzz=0 -s -p1 -i "$pub/query-locality/demand.patch"
patch --fuzz=0 -s -p1 -i "$pub/query-locality/numeric/operands.patch"
for m in Winner Public Roster Complete; do cp "$pub/$m.lean" proofs/; done
cp "$pub/../../../no-clobber/owner-move/source-proof/Frame.lean" proofs/
cp "$pub/retirement/Retirement.lean" "$pub/query-locality/Local.lean" proofs/
cp "$pub/query-locality/numeric/GeneralNumeric.lean" "$pub/source-case/Slot.lean" proofs/
patch --fuzz=0 -s proofs/Public.lean "$pub/posix.patch"
for change in slot suffix; do
    patch --fuzz=0 -s proofs/Slot.lean "$pub/source-case/general/$change.patch"
done
patch --fuzz=0 -s -p1 -i "$pub/source-case/general/whole-review/target.patch"
./proofs/check
lake build patchelf
printf '%s  %s\n' 26aedc6a15c54f3d73ed51af1ffa1eb1db7e84c5ca577dd9c93fd9835583a70d .lake/build/bin/patchelf | sha256sum -c -
