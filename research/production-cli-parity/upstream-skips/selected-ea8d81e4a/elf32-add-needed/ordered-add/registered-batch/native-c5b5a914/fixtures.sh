#!/bin/sh
# AArch64 comparison host. Fixed original build paths occur in fixture debug data.
set -eu
stage=$(realpath "$1"); repo=$(realpath "$2"); cache=${PATCHELF_RESEARCH_CACHE:-"$HOME/.cache/patchelf-research"}
coord=/tmp/patchelf-c6-suite-yIs0vx3G
zshprefix=/tmp/patchelf-production-suite-mo5suxcq
mkdir "$coord"
mkdir "$coord/up" "$coord/build" "$stage/local"
git -C "$repo" archive 2b4b49d36b62690860414dd127f567be4f1f3208 | tar x -C "$coord/up"
git -C "$repo" archive fe6e3bea75ad49e52763fd238a8bb9b1dca33687 lean/tests tests | tar x -C "$stage/local"
(cd "$coord/up" && sh bootstrap.sh)
(cd "$coord/build" && "$coord/up/configure" && make -C tests -j6 check-TESTS TESTS=)
mkdir -p "$coord/build/src"
ln -s "$coord/up" "$stage/up"
for name in run-parity trace-cli;do git -C "$repo" show "b060aa6f:research/production-cli-parity/$name.py" >"$stage/$name.py";done
rec="$cache/retired-experiments/suite-native-parents-20261120/recover.py"
python3 "$rec" "$stage/tools" completion-tools/prefix/bin/zsh completion-tools/prefix/lib/zsh completion-tools/prefix/share/zsh usr/bin/qemu-x86_64-static
mkdir "$zshprefix"
ln -s "$stage/tools/completion-tools" "$zshprefix/completion-tools"
