#!/usr/bin/env bash
set -eu
packet=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$packet" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
git -C "$repo" archive a7b8573cc editor | tar -xC "$work"
build() {
  (cd "$work/editor" && lake build patchelf)
  cp "$work/editor/.lake/build/bin/patchelf" "$work/$1"
}
build baseline
(cd "$work" && patch -p1 < "$packet/resident.patch")
build resident
(cd "$work" && patch -p1 < "$packet/fresh.patch")
build fresh
(cd "$work/editor" && lake build Editor.TerminalRow Editor.DynamicPrefixProof)
for name in resident fresh; do
  python3 -B "$packet/retained.py" "$repo" "$work/$name.json" "$work/baseline" "$work/$name"
done
python3 -B "$packet/ordinary.py" "$repo" "$work/ordinary.json" "$work/baseline" "$work/resident" "$work/fresh"
python3 - "$packet" "$work" <<'PY'
import sys,gzip,json
from pathlib import Path
packet,work=map(Path,sys.argv[1:])
for name in ['resident','fresh','ordinary']:
    observed=json.loads((work/(name+'.json')).read_text())
    expected=json.loads(gzip.decompress((packet/(name+'.json.gz')).read_bytes()))
    # The reference compiler records its private absolute C++ source pathname.
    for data in (observed,expected):
        (data.get('tools') or data['digests']).pop('cpp')
    assert observed==expected,name
    print(name,len(observed['cases']),'cases and Lean native digests reproduced')
PY
