"""Reconstruct the pinned parser pair and check every transport theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[3]
patches = here.parent / "implementations"
old_commit = "6e2c9c9f83f2262b1441191a0618f1922251935f"
old = subprocess.check_output(["git", "-C", root, "show", f"{old_commit}:editor/Main.lean"])
digest = lambda data: hashlib.sha256(data).hexdigest()
with tempfile.TemporaryDirectory() as stage:
    stage = Path(stage)
    src = stage / "editor/Main.lean"
    src.parent.mkdir()
    old_path = stage / "base.lean"
    old_path.write_bytes(old)
    src.write_bytes(old)
    for name in ("steps", "continuations", "grouped", "selected-filename"):
        subprocess.run(["git", "apply", "--include=editor/Main.lean", patches / (name + ".patch")],
                       cwd=stage, check=True)
    new = src.read_bytes()
    assert digest(new) == "2ee1f5e5147e24fd084a7cbe3f2da3ca1dd74c84b86856dc40141d2c484a35ee"
    terms = subprocess.check_output([sys.executable, here / "fields.py", old_path, src])
    names = re.findall(rb"private theorem (legacy_\w+)", terms)
    assert len(names) == len(set(names)) == 31
    src.write_bytes(new + terms + b"".join(b"#print axioms " + n + b"\n" for n in names))
    env = dict(os.environ)
    env.setdefault("LEAN_PATH", str(root / "editor/.lake/build/lib/lean"))
    checked = subprocess.run(["lean", "-DwarningAsError=true", "-o", "Main.olean", "Main.lean"],
                             cwd=src.parent, env=env, capture_output=True, check=True, text=True)
    rows = checked.stdout.splitlines()
    assert len(rows) == len(names) and not checked.stderr
    for name, row in zip(names, rows):
        assert f".{name.decode()}' depends on axioms: [propext, Classical.choice, Quot.sound]" in row
    print(json.dumps(dict(original_commit=old_commit, original_sha256=digest(old),
                          candidate_sha256=digest(new), transport_sha256=digest(terms),
                          generated_lines=len(terms.splitlines()), checked=len(names),
                          axioms=["propext", "Classical.choice", "Quot.sound"]), indent=2))
