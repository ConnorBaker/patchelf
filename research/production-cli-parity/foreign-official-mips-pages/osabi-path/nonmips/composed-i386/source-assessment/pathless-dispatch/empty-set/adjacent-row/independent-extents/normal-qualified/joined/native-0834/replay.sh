#!/bin/sh
set -eu
R=$(realpath "$1"); D=$(realpath "$2"); S=$(realpath "$3"); cli=$(realpath "$4"); self=$(dirname "$(realpath "$0")")
v=0834265e405e6e8a8ccaab78c8fdb642c58a1a6c
old=$(dirname "$(git -C "$R" diff-tree --no-commit-id --name-only -r 3cc4210a2 | rg '/README.md$')")
rel=$(dirname "$(git -C "$R" diff-tree --no-commit-id --name-only -r d8c95dd69 | rg '/README.md$')")
mkdir "$D/joined" "$D/witness"
cp "$R/$old/bindings.json.gz" "$R/$old/suite.json.gz" "$D/joined/"
cp -r "$self" "$D/packet"
sh "$R/$rel/../../fixtures.sh" "$D" "$R"
python3 "$R/$rel/prepare-guests.py" "$D" "$R"
git -C "$R" show df04b593e:research/cleanup/20261121/i386-standalone-set/sources-and-evidence.tar.gz | tar xz -C "$D/witness" startup-J startup-equal startup-changing
h=1b2e920ddecb3a580041bdf48f26b4ae3e48b58cf431d493c736c1b79b47d281
zstd -qdc "$HOME/.cache/patchelf-research/verified-native/$h/patchelf.zst" >"$D/previous"
chmod 555 "$D/previous"; echo "$h  $D/previous" | sha256sum -c -
sh "$self/build.sh" "$R" "$D" "$S" "$cli" "$v"
python3 "$self/bind.py" "$D" "$R" "$v"
python3 "$self/run.py" "$D" "$R" "$v"
sh "$self/test.sh" "$D" "$R" "$S"
python3 "$self/diagnostics.py" "$D"
python3 "$self/check.py" "$D" "$self"
