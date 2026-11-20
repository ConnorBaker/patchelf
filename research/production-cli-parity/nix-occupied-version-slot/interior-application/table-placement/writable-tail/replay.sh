#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?new result directory}
compiler=${2:?Lean 4.29.1}
joint=${3:?frozen 6e editor}
reference=${4:?reference editor}
mkdir -p "$out"
out=$(cd "$out" && pwd)
gzip -dc "$here/opaque-original.gz" >"$out/original"
chmod +x "$out/original"
cp "$here/WritableTail.lean" "$out/"
cd "$out"
export LEAN_PATH="$out:${LEAN_PATH:?frozen 6e384fd4 project and Cli library}"
"$compiler" -DwarningAsError=true -o WritableTail.olean WritableTail.lean
"$compiler" --run WritableTail.lean original "$(cat "$here/request")" candidate
chmod +x candidate
python3 "$here/compare.py" "$out/original" "$out/candidate" "$reference" "$joint" "$here/request" "$here/memory.gdb" "$out/comparison"
python3 "$here/alias.py" "$out/original" "$out"
for name in retained-letter unchanged-terminator same-dynamic-high; do
  "$compiler" --run WritableTail.lean "$name" "$(cat "$here/request")" "$name.out"
done
if "$compiler" --run WritableTail.lean changed-dynamic-value "$(cat "$here/request")" changed.out; then
  echo "changed opaque program byte unexpectedly admitted" >&2
  exit 1
fi
