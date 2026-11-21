#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PATH="$SDK/bin:$PATH"
"$here/../build.sh" "$work"
export LEAN_PATH="$work:$LEAN_PATH"
cd "$here"
lean -DwarningAsError=true -o "$work/Candidate.olean" Candidate.lean
lean -DwarningAsError=true -o "$work/Inclusion.olean" Inclusion.lean
(cd "$work" && leanchecker Candidate && leanchecker Inclusion)
lean -DwarningAsError=true CheckInputs.lean
python3 - "$work" <<'PY'
import hashlib, json, pathlib, subprocess, sys
work = pathlib.Path(sys.argv[1])
receipt = json.loads(pathlib.Path('bindings.json').read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for name, checks in receipt['nodes'].items():
    source = pathlib.Path(name + '.lean')
    assert sha(source) == checks['source']
    assert sha(work/(name + '.olean')) == checks['olean']
    paths = map(pathlib.Path, subprocess.check_output(['lean','--deps',source],text=True).splitlines())
    assert {p.name:sha(p) for p in paths} == checks['imports']
PY
python3 controls.py "$work/fixtures" "$REFERENCE_PATCHELF" > "$work/results.json"
cmp results.json "$work/results.json"
