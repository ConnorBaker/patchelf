#!/bin/sh
set -eu
case_dir=$(CDPATH="" cd "$(dirname "$0")" && pwd)
repo=$(git -C "$case_dir" rev-parse --show-toplevel)
base=1621f48b80cfb7032170476f48c108aba22ed255
reference=2b4b49d36b62690860414dd127f567be4f1f3208
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
git -C "$repo" archive "$base" editor | tar -x -C "$work"
cd "$work"
(cd editor && lake build)
cp editor/.lake/build/bin/patchelf selected
mkdir upstream
for name in patchelf.cc patchelf.h elf.h; do
    git -C "$repo" show "$reference:src/$name" > "upstream/$name"
done
c++ -std=c++17 -O0 -D_FILE_OFFSET_BITS=64 upstream/patchelf.cc -o upstream/patchelf
git apply "$case_dir/candidate.patch"
(cd editor && lake build)
# 'lake build' resolves the Batteries revision locked by the archived source.
(cd editor/proofs && lake build && lake env leanchecker --fresh Audit)
cp "$case_dir/FileSequence.lean" .
export LEAN_PATH="$work:$work/editor/proofs/.lake/build/lib/lean:$work/editor/.lake/build/lib/lean:$work/editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"
lean -DwarningAsError=true -o FileSequence.olean FileSequence.lean
leanchecker --fresh FileSequence
python3 "$case_dir/trials.py"
sha256sum selected editor/.lake/build/bin/patchelf
