#!/bin/sh
set -eu
unset LEAN_PATH
here=$(dirname "$(realpath "$0")")
pub=$(realpath "$here/../../shared-path-inventory/fitting-private/acquisition/publication")
repo=$(git -C "$here" rev-parse --show-toplevel)
variant=${1:-strict}
case "$variant" in strict|ordinary-set) ;; *) exit 2 ;; esac
work=$(mktemp -d -t patchelf-named-proof-XXXXXXXX)
trap 'rm -rf "$work"' EXIT
git -C "$repo" archive dddfd3e8ff7a36963247fffe8920ee9b97792136 editor | tar -x -C "$work"
cd "$work"
patch --fuzz=0 -s -p1 -i "$here/candidate.patch"
if [ "$variant" = ordinary-set ]; then
    patch --fuzz=0 -s -p1 -i "$here/ordinary-set/product.patch"
fi
cd editor
patch --fuzz=0 -s -p1 -i "$pub/query-locality/demand.patch"
patch --fuzz=0 -s -p1 -i "$pub/query-locality/numeric/operands.patch"
for m in Winner Public Roster Complete; do cp "$pub/$m.lean" proofs/; done
cp "$pub/../../../no-clobber/owner-move/source-proof/Frame.lean" proofs/
cp "$pub/retirement/Retirement.lean" "$pub/query-locality/Local.lean" proofs/
cp "$pub/query-locality/numeric/GeneralNumeric.lean" "$pub/source-case/Slot.lean" proofs/
cp "$here/Named.lean" "$pub/source-case/general/origin/Origin.lean" proofs/
patch --fuzz=0 -s proofs/Public.lean "$pub/posix.patch"
for change in slot suffix; do patch --fuzz=0 -s proofs/Slot.lean "$pub/source-case/general/$change.patch"; done
patch --fuzz=0 -s -p1 -i "$pub/source-case/general/whole-review/target.patch"
patch --fuzz=0 -s -p1 -i "$here/file-proof.patch"
if [ "$variant" = ordinary-set ]; then
    patch --fuzz=0 -s -p1 -i "$here/ordinary-set/proof.patch"
    native=b0e7b8c6a92836fe9bfc4b966152dc0a76d9903b65d68ef0fab215cf013597fe
else
    native=6abb91c67cd1558ca9cfb82d5c9730086389447df57a06989b66b15ba6de8d93
fi
sed -i 's/"Slot"]/"Slot", "Named", "Origin"]/' proofs/lakefile.toml
sed -i '1i import Origin' proofs/Audit.lean
sed -i 's/Fit.qualify]/Fit.qualify, ``Fit.Origin.environments]/' proofs/Audit.lean
./proofs/check
lake build patchelf
printf '%s  %s\n' "$native" .lake/build/bin/patchelf | sha256sum -c -
lake -d proofs env python3 "$here/source.py" "$work/editor" "$work/editor"
