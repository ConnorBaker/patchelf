#!/bin/sh
# Reproduce the tracked product suite on the AArch64 research host.
set -eu
repo=${1:-$(git rev-parse --show-toplevel)}
cache=${PATCHELF_RESEARCH_CACHE:-$HOME/.cache/patchelf-research}
source=303924233674b121d832320344304d976c76211b
editor=418aeaf9ab808ed5f023efe0d85787b339d065ac6450b95ef369c18c7f3c9def
archive=$cache/retired-experiments/suite-native-parents-20261120
temp=$(mktemp -d)
trap 'rm -r -- "$temp"' EXIT
mkdir "$temp/product"
git -C "$repo" archive "$source" lean/tests tests > "$temp/tests.tar"
tar -xf "$temp/tests.tar" -C "$temp/product"
zstd -q -d -c -- "$cache/verified-native/$editor/patchelf.zst" > "$temp/patchelf"
chmod 555 "$temp/patchelf"
printf '%s  %s\n' "$editor" "$temp/patchelf" | sha256sum -c -
python3 "$archive/recover.py" "$temp/tools" usr/bin/qemu-x86_64-static
export PATCHELF_BIN="$temp/patchelf"
export PATCHELF_C_BIN="$archive/linked-inputs/direct/reference-patchelf"
export PATCHELF_UPSTREAM_2B4B49D="$PATCHELF_C_BIN" PATCHELF_REFERENCE="$PATCHELF_C_BIN"
export PATCHELF_TEST_LS=/nix/store/2gfxiwls9hbgwdwcy43mprchwsq36mg6-coreutils-9.11/bin/ls
export PATCHELF_TEST_LS_RUNNER="$temp/tools/usr/bin/qemu-x86_64-static"
cd "$temp/product"
sh lean/tests/run.sh
