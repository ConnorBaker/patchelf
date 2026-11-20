"""Check the actual f8 runFlags, a supplied frozen native binary, and the original-source qualifier."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for name in ("lean", "editor", "sources", "requests", "out"):
    p.add_argument("--"+name, type=Path, required=True)
p.add_argument("--lean-path", required=True, help="rehydrated concrete two-mode proof and product imports")
a = p.parse_args()
a.out.mkdir()
root = Path(__file__).resolve().parent
env = {**os.environ, "LEAN_PATH": a.lean_path}
hashfile = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
records = []
for case in ("cli", "lib"):
    src = a.sources / (case+"-cached")
    req = a.requests / case / "request"
    before = hashfile(src)
    for mode in ("plain", "force"):
        left = a.out / (case+"."+mode+".native")
        right = a.out / (case+"."+mode+".f8")
        flags = (["--force-rpath"] if mode == "force" else []) + ["--set-rpath", req.read_bytes().decode("utf-8"), "--output"]
        native = subprocess.run([a.editor, *flags, left, src], check=True, capture_output=True)
        vm = subprocess.run([a.lean, "--run", root/"CacheModeEditor.lean", *flags, right, src], check=True, capture_output=True, env=env)
        if left.read_bytes() != right.read_bytes() or before != hashfile(src):
            raise RuntimeError(f"native/VM/source disagreement for {case} {mode}")
        proof = subprocess.run([a.lean, "--run", root.parent/"src"/"CacheModeWitness.lean", mode, src, req, right, right],
                               check=True, capture_output=True, env=env)
        records.append(dict(case=case,mode=mode,source=before,request=hashfile(req),output=hashfile(right),
                            bytes=right.stat().st_size,qualified=proof.stdout.decode().strip(),
                            native_stderr=native.stderr.decode(),f8_stderr=vm.stderr.decode()))
(a.out/"results.json").write_text(json.dumps(records,indent=2)+"\n")
