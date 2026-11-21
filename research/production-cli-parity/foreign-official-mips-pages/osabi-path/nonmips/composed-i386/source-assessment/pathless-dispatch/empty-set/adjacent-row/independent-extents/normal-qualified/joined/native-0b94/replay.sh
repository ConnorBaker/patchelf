#!/bin/sh
set -eu
repo=$(realpath "$1")
stage=$(realpath "$2")
sdk=$(realpath "$3")
cli=$(realpath "$4")
p=$(dirname "$(realpath "$0")")
rev=0b94babb4b7da43fda713e8df01c111b86a35556
prior=$repo/$(dirname "$(git -C "$repo" diff-tree --no-commit-id --name-only -r d8c95dd69 | rg '/README.md$')")
mkdir "$stage/joined"
cp "$prior/suite.json.gz" "$prior/bindings.json.gz" "$stage/joined/"
cp -r "$p" "$stage/packet"
sh "$prior/../../fixtures.sh" "$stage" "$repo"
python3 "$prior/prepare-guests.py" "$stage" "$repo"
priorHash=b141c20bbcde816909dc52bf56a2a551b50379de26a2d79d63cb72eba602d783
zstd -qdc "$HOME/.cache/patchelf-research/verified-native/$priorHash/patchelf.zst" > "$stage/previous"
chmod 555 "$stage/previous"
echo "$priorHash  $stage/previous" | sha256sum -c -
sh "$p/build.sh" "$repo" "$stage" "$sdk" "$cli" "$rev"
python3 "$p/bind.py" "$stage" "$repo" "$rev"
python3 "$p/run.py" "$stage" "$repo" "$rev"
for ed in candidate previous; do
  python3 "$p/extents.py" "$stage" "$stage/$ed" "$stage/$ed-extents.json"
  python3 "$p/ordinary.py" "$stage" "$repo" "$stage/$ed" "$stage/$ed-ordinary.json"
done
python3 "$p/matrix.py" "$stage"
python3 "$p/guests.py" "$stage" "$repo" > "$stage/guests.json"
python3 "$p/effects.py" "$stage" "$repo" > "$stage/effects.json"
python3 "$p/direct.py" "$stage" "$sdk"
python3 "$p/debug.py" "$stage" "$repo"
python3 "$prior/../../focused.py" "$stage" "$stage/previous"
python3 "$p/check-results.py" "$stage" "$p"
