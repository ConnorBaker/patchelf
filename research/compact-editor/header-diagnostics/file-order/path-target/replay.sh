#!/bin/sh
set -eu
packet=$(CDPATH="" cd "$(dirname "$0")" && pwd)
repo=$(git -C "$packet" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
git -C "$repo" archive d19257ac571c896d2862883266ea23b64ceffc72 editor | tar -x -C "$work"
cd "$work"
(cd editor && lake build)
cp editor/.lake/build/bin/patchelf selected
mkdir upstream
for file in patchelf.cc patchelf.h elf.h; do
    git -C "$repo" show "2b4b49d36b62690860414dd127f567be4f1f3208:src/$file" > "upstream/$file"
done
c++ -std=c++17 -O0 -D_FILE_OFFSET_BITS=64 upstream/patchelf.cc -o upstream/patchelf
git apply "$packet/target.patch" "$packet/test.patch"
(cd editor && lake build)
cp editor/.lake/build/bin/patchelf target-native
(cd editor/proofs && lake build && lake env leanchecker --fresh Audit)
cp "$packet/Named.lean" .
LEAN_PATH="$work/editor/.lake/build/lib/lean:$work/editor/proofs/.lake/packages/batteries/.lake/build/lib/lean" lean -DwarningAsError=true Named.lean
python3 "$packet/check.py"
PYTHONPATH=editor/tests python3 - <<'PY'
from pathlib import Path
from comparison import dynamic, libraries, library, sections, run
import named_paths
w=Path.cwd()
pkg=w/"named-pkg"
pkg.mkdir()
libraries(pkg)
named_paths.check(w/"upstream/patchelf",w/"target-native",pkg,run,library,sections,dynamic)
PY
git apply "$packet/isolated-writer.patch"
(cd editor && lake build)
python3 "$packet/writer.py"
if (cd editor/proofs && lake build OneInput > "$work/writer-client.log" 2>&1); then
    echo "writer comparison unexpectedly built the original file-action law" >&2
    exit 1
fi
grep 'Tactic.*rfl.*failed' writer-client.log
sha256sum selected target-native editor/.lake/build/bin/patchelf
