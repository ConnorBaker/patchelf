#!/bin/sh
set -eu
R=$(realpath "$1"); D=$(realpath "$2"); S=$(realpath "$3"); cli=$(realpath "$4"); self=$(dirname "$(realpath "$0")")
v=ad5f4ea96c8679ba6a978bda009c366d1b708d87
dir(){ dirname "$(git -C "$R" diff-tree --no-commit-id --name-only -r "$1" | rg '/README.md$')"; }
old=$R/$(dir 1ae634200);rel=$R/$(dir d8c95dd69)
mkdir "$D/parent"; cp "$old/"*.json.gz "$D/parent/"
sh "$rel/../../fixtures.sh" "$D" "$R"
python3 "$rel/prepare-guests.py" "$D" "$R"
h=67ab9340deac50c6420ba65ca1be91798627e5ea00f986760bdacd282f96c720
zstd -qdc "$HOME/.cache/patchelf-research/verified-native/$h/patchelf.zst" >"$D/previous"
chmod 555 "$D/previous"; echo "$h  $D/previous" | sha256sum -c -
sh "$old/build.sh" "$R" "$D" "$S" "$cli" "$v"
python3 "$self/bind.py" "$D" "$R" "$v"
python3 "$self/run.py" "$D" "$R" "$v"
python3 "$self/growth.py" "$D" "$R"
python3 "$self/growing-guest.py" "$D" "$R"
python3 "$old/packages.py" "$D"
python3 "$old/dual.py" "$D" "$R"
p=$D/product/lean;export LEAN_PATH="$p/.lake/build/lib/lean:$p/.lake/packages/Cli/.lake/build/lib/lean"
mkdir "$D/masked";src=$D/up/tests/no-rpath-prebuild/no-rpath-amd64
"$S/bin/lean" --run "$self/Encoded.lean" "$src" "$D/masked"
(cd "$D/masked" && sha256sum -c "$self/encoded.sha256")
"$S/bin/lean" --run "$self/Placement.lean" "$src" >"$D/placements.log"; cmp "$D/placements.log" "$self/prior-placements.log"
"$S/bin/lean" -DwarningAsError=true "$old/LibraryApi.lean"
python3 "$self/check.py" "$D" "$self"
