#!/bin/bash
# Arguments: research checkout, empty working directory, Lean 4.29.1 SDK, pinned Cli checkout.
set -eu
R=$(realpath "$1");D=$(realpath "$2");S=$(realpath "$3");cli=$(realpath "$4")
self=$(dirname "$(realpath "$0")");Q=$(dirname "$self")/native-b61d
dir(){ dirname "$(git -C "$R" diff-tree --no-commit-id --name-only -r "$1" | rg '/README.md$')"; }
old=$R/$(dir 1ae634200);rel=$R/$(dir d8c95dd69)
v=c326f2bad8e2cdefff446e7c8ed096d463d9a195
mkdir "$D/parent" "$D/packet"
cp "$Q/"{bindings,suite}.json.gz "$D/parent/"
cp "$Q/"{alias-expected,phase-controls}.json "$D/packet/"
cp "$Q/"{cache,edges,redundant,bind,run,alias,variants}.py "$D/packet/"
sed -i 's/1714d8bd55e398347176b1974d3bec9028fb3faf/aed45230960a88fca9f1fc61877e69d68f75ef0f/' "$D/packet/run.py"
sh "$rel/../../fixtures.sh" "$D" "$R"
python3 "$rel/prepare-guests.py" "$D" "$R"
h=8216e4a6b6289069b918358c14093c4c5d789af24fcce98c7bf95eaec0744221
zstd -qdc "$HOME/.cache/patchelf-research/verified-native/$h/patchelf.zst" > "$D/previous"
chmod 555 "$D/previous"; echo "$h  $D/previous"|sha256sum -c -
rec=$HOME/.cache/patchelf-research/retired-experiments/suite-native-parents-20261120
ref=$rec/linked-inputs/direct/reference-patchelf
echo "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261  $ref" | sha256sum -c -
python3 "$rec/recover.py" "$D/mips" usr/bin/qemu-mipsel-static cross-mips/prefix/usr/mipsel-linux-gnu/lib/ld.so.1 cross-mips/prefix/usr/mipsel-linux-gnu/lib/libc.so.6
m=$D/inputs-mips;mkdir "$m"
for n in source libfoo libbar; do
  git -C "$R" show "471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/$n.gz" | gzip -dc >"$m/$n"
done
cp "$m/libfoo" "$m/libfoo.so";cp "$m/libbar" "$m/libbar.so"
"$ref" --build-resolution-cache --output "$m/cached" "$m/source"
sed -i "s/if ed=='candidate' and (name,action) in gold:/if ed=='previous' and (name,action) in gold:/" "$D/packet/cache.py"
cp "$self/rows.py" "$self/transitive.py" "$D/packet/"
sh "$old/build.sh" "$R" "$D" "$S" "$cli" "$v"
python3 "$Q/bind.py" "$D" "$R" "$v"
python3 "$D/packet/run.py" "$D" "$R" "$v"
p=$D/product/lean
export LEAN_PATH="$p/.lake/build/lib/lean:$p/.lake/packages/Cli/.lake/build/lib/lean"
"$S/bin/lean" -DwarningAsError=true "$old/LibraryApi.lean"
export PYTHONDONTWRITEBYTECODE=1
for n in cache edges redundant rows transitive;do python3 "$D/packet/$n.py" "$D";done
python3 "$self/check.py" "$D" "$self"
