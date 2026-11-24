#!/bin/sh
# Supply the pinned Linux AArch64 Lean SDK on PATH.
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
stage=$(mktemp -d "${TMPDIR:-/tmp}/patchelf-nominal-replay-XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
trap 'exit 1' HUP INT TERM
git -C "$repo" archive -o "$stage/editor.tar" 392703b1941fe471ac03553830d08214620cf00a editor
tar -xf "$stage/editor.tar" -C "$stage"
(cd "$stage" && git apply "$here/nominal.patch")
(cd "$stage/editor" && lake build patchelf)
bin="$stage/editor/.lake/build/bin/patchelf"
printf '%s  %s\n' 5c25d7b94514dbfd4819a6329f10645ed53d96a56294748b3e5f375be3fe4469 "$bin" | sha256sum -c -
proofs="$stage/editor/proofs"
battery="$proofs/.lake/packages/batteries"
mkdir -p "$(dirname "$battery")"
git clone -q --shared "$repo/editor/proofs/.lake/packages/batteries" "$battery"
pin=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["packages"][0]["rev"])' "$proofs/lake-manifest.json")
git -C "$battery" checkout -q --detach "$pin"
(cd "$proofs" && lake build Audit && lake env leanchecker --fresh Audit)
lp=$(cd "$proofs" && lake env printenv LEAN_PATH)
cp "$repo/research/compact-editor/resolution-note/first-build/affine-resource/ordered-programs/PngPlacement.lean" "$stage/"
(cd "$stage" && LEAN_PATH="$lp" lean -DwarningAsError=true -o PngPlacement.olean PngPlacement.lean)
python3 -B "$here/../consumer/replay.py" --candidate "$bin" > "$stage/result.json"
cmp "$here/../consumer/candidate.json" "$stage/result.json"
