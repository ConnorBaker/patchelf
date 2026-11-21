#!/bin/sh
set -eu
R=$(realpath "$1"); D=$(realpath "$2"); S=$(realpath "$3"); cli=$(realpath "$4"); self=$(dirname "$(realpath "$0")")
v=12b5c9f244ecdf4187c5cdf20094d15729e4d958
old=$(dirname "$(git -C "$R" diff-tree --no-commit-id --name-only -r 072306e81 | rg '/README.md$')")
rel=$(dirname "$(git -C "$R" diff-tree --no-commit-id --name-only -r d8c95dd69 | rg '/README.md$')")
mkdir "$D/parent" "$D/witness"
cp "$R/$old/bindings.json.gz" "$R/$old/suite.json.gz" "$D/parent/"
cp -r "$self" "$D/packet"
sh "$R/$rel/../../fixtures.sh" "$D" "$R"
python3 "$R/$rel/prepare-guests.py" "$D" "$R"
git -C "$R" show df04b593e:research/cleanup/20261121/i386-standalone-set/sources-and-evidence.tar.gz | tar xz -C "$D/witness" startup-J startup-equal startup-changing
h=b1da182d50ac4535a5de7e14daafa8b85e245e85dc7bd758a94c09e69a4912a8
zstd -qdc "$HOME/.cache/patchelf-research/verified-native/$h/patchelf.zst" >"$D/previous"
chmod 555 "$D/previous"; echo "$h  $D/previous" | sha256sum -c -
sh "$self/build.sh" "$R" "$D" "$S" "$cli" "$v"
python3 "$self/bind.py" "$D" "$R" "$v"
python3 "$self/run.py" "$D" "$R" "$v"
sh "$self/test.sh" "$D" "$R" "$S"
python3 "$self/diagnostics.py" "$D"
python3 "$self/dual.py" "$D" "$R"
python3 "$self/proof-overlap.py" "$D" "$R"
LEAN_PATH="$D/product/lean/.lake/build/lib/lean:$D/product/lean/.lake/packages/Cli/.lake/build/lib/lean" "$S/bin/lean" -DwarningAsError=true "$self/LibraryApi.lean"
python3 "$self/check.py" "$D" "$self"
