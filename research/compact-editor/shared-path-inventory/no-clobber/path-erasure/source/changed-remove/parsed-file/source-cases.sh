#!/bin/sh
set -eu
# Pass either built 34-root editor and an optional Nix libpng pathname.
editor=$(cd "$1" && pwd)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
sed 's/let some p := PathRemoval.construct src/let some ⟨p,_⟩ := PathRemoval.fromOriginal src/' "$here/../Probe.lean" > Probe.lean
export LEAN_PATH="$work:$(cd "$editor" && lake -d proofs env printenv LEAN_PATH)"
sed -n '/^tool="\$editor/,$p' "$here/../replay.sh" > fixtures.sh
. ./fixtures.sh
