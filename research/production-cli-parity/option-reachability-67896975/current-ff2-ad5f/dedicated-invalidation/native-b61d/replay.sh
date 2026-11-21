#!/bin/sh
# Supply repository, empty directory, SDK 4.29.1 and exact 7802da01 Cli checkout.
set -eu
R=$(realpath "$1"); D=$(realpath "$2"); S=$(realpath "$3"); cli=$(realpath "$4")
self=$(dirname "$(realpath "$0")")
v=b61dc956d23b8caf5b8bed53e8d147a956021fec
dir(){ dirname "$(git -C "$R" diff-tree --no-commit-id --name-only -r "$1" | rg '/README.md$')"; }
old=$R/$(dir 1ae634200);last=$R/$(dir 1714d8bd5);rel=$R/$(dir d8c95dd69)
mkdir "$D/parent" "$D/packet"
cp "$last/bindings.json.gz" "$last/suite.json.gz" "$D/parent/"
cp "$self/phase-controls.json" "$self/alias-expected.json" "$D/packet/"
sh "$rel/../../fixtures.sh" "$D" "$R"
python3 "$rel/prepare-guests.py" "$D" "$R"
h=6ecf848731cd73d7927cc1417dcef335cba6329e9b52443b224537ac5b652192
zstd -qdc "$HOME/.cache/patchelf-research/verified-native/$h/patchelf.zst" >"$D/previous"
chmod 555 "$D/previous"
echo "$h  $D/previous" | sha256sum -c -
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
sh "$old/build.sh" "$R" "$D" "$S" "$cli" "$v"
python3 "$self/bind.py" "$D" "$R" "$v"
python3 "$self/run.py" "$D" "$R" "$v"
export PYTHONDONTWRITEBYTECODE=1
for n in cache edges redundant; do python3 "$self/$n.py" "$D"; done
python3 "$old/packages.py" "$D"
python3 "$old/dual.py" "$D" "$R"
python3 "$last/growth.py" "$D" "$R"
python3 "$last/growing-guest.py" "$D" "$R"
p=$D/product/lean;export LEAN_PATH="$p/.lake/build/lib/lean:$p/.lake/packages/Cli/.lake/build/lib/lean"
"$S/bin/lean" -DwarningAsError=true "$old/LibraryApi.lean"
"$S/bin/lean" -DwarningAsError=true "$rel/../DirectApiCheck.lean"
python3 "$self/check.py" "$D" "$self"
