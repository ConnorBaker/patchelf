#!/bin/sh
# Research repo, empty stage, SHA-selected SDK root, and local Cli checkout.
set -eu
R=$(realpath "$1");d=$(realpath "$2");sdk=$(realpath "$3");cli=$(realpath "$4");self=$(dirname "$(realpath "$0")")
dir(){ dirname "$(git -C "$R" diff-tree --no-commit-id --name-only -r "$1" | rg '/README.md$')"; }
base=$R/$(dir 3c143aead); binder=$R/$(dir aed452309); build=$R/$(dir 1ae634200)
revision=31d92f8f1bf5b4beed9c188e993aeba9688fe685
native=08fab0861f3363a70dd0646ae4ba89a1cf9a169a5fd120b91aa2bffe189ccbcd
cache=$HOME/.cache/patchelf-research
mkdir "$d/parent" "$d/inputs";cp "$base/bindings.json.gz" "$d/parent/"
zstd -qdc "$cache/verified-native/$native/patchelf.zst" > "$d/previous"
chmod 555 "$d/previous"
echo "$native  $d/previous" | sha256sum -c -
sh "$build/build.sh" "$R" "$d" "$sdk" "$cli" "$revision"
python3 "$binder/bind.py" "$d" "$R" "$revision"
python3 "$self/transport.py" "$d" "$R" "$base"
cmp "$d/transport.json" "$self/transport.json";cmp "$d/census.json" "$self/census.json"
git -C "$R" show 2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386 > "$d/inputs/i386"
git -C "$R" show 471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz |gzip -dc > "$d/inputs/mips"
cpp=$cache/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf
echo "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261  $cpp" |sha256sum -c -
"$cpp" --build-resolution-cache --output "$d/inputs/cached" "$d/inputs/mips"
PYTHONDONTWRITEBYTECODE=1 python3 "$self/smoke.py" "$d" "$binder"
cmp "$d/smoke.json" "$self/smoke.json"
