#!/bin/sh
# One clean normal default build. Arguments: research Git checkout, empty stage, SDK root, local pinned Cli checkout.
set -eu
repo=$(realpath "$1"); stage=$(realpath "$2"); sdk=$(realpath "$3"); cli=$(realpath "$4")
rev=f6645b382e4a20170597d276320fb18972cc3a0e
test "$(git -C "$cli" rev-parse HEAD)" = 7802da01beb530bf051ab657443f9cd9bc3e1a29
mkdir "$stage/product"
git -C "$repo" archive "$rev" lean version | tar x -C "$stage/product"
cd "$stage/product/lean"
mkdir -p .lake/packages
git clone --quiet --local "$cli" .lake/packages/Cli
git -C .lake/packages/Cli remote set-url origin https://github.com/leanprover/lean4-cli.git
test ! -e .lake/build
PATH="$sdk/bin:$PATH" env -u LEAN_PATH -u LEAN_SRC_PATH "$sdk/bin/lake" build
