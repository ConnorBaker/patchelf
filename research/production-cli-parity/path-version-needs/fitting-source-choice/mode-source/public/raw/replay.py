"""Replay the formal source qualification, normal editor, and Nix regular-file scanner."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

cli = argparse.ArgumentParser(description=__doc__)
for opt in ["git", "sdk", "public-imports", "editor", "scanner", "store", "out"]:
    cli.add_argument("--" + opt, required=True, type=Path)
a = cli.parse_args()
out = a.out.resolve()
out.mkdir(parents=True, exist_ok=False)
art = out / "art"
art.mkdir()
src = out / "source"
src.mkdir()
here = Path(__file__).resolve().parent
env = dict(os.environ, PATH=str(a.sdk.resolve() / "bin")+os.pathsep+os.environ["PATH"], LEAN_PATH=os.pathsep.join([str(art), str(a.public_imports.resolve())]))
lean = a.sdk.resolve() / "bin/lean"
root = "research/production-cli-parity/"
frame = root + "installed-nix-version-needs/new-spelling/nar-regular-framing/"
files = {
    "LiveNameInfix": ("b4c46ce7", root + "nix-live-name-infix/LiveNameInfix.lean"),
    "ReferenceCover": ("4a72a3d3", root + "nix-cleanup-reference-coverage/ReferenceCover.lean"),
    "Framing": ("4c99a2ce", frame + "Framing.lean"),
    "RawBridge": ("4c99a2ce", frame + "RawBridge.lean"),
}
def run(argv):
    return subprocess.run(argv, text=True, check=True, capture_output=True, env=env).stdout

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

for name, (rev, file) in files.items():
    (src / (name + ".lean")).write_text(run(["git", "-C", a.git, "show", rev + ":" + file]))
(src / "RawMode.lean").write_bytes((here / "RawMode.lean").read_bytes())
build = {}
for name in [*files, "RawMode"]:
    source = src / (name + ".lean")
    obj = art / (name + ".olean")
    log = run([lean, "-DwarningAsError=true", "--root=" + str(src), "-o", obj, source])
    build[name] = dict(source=sha(source), artifact=sha(obj), axioms=log.splitlines())
run([a.sdk.resolve() / "bin/leanchecker", "RawMode"])
key = b"sdfjjsa4m5m5pddbg7qqd7zymszfpnm3"
nix_name = key.decode() + "-libseccomp-2.6.1-lib"
original = a.store.resolve()
assert sha(original) == "55444970cf04f83865aeec71fbc237ca0879b2bed9b7bbc9108ad47d6de429f3"
marked = out / "marked.so"
data = bytearray(original.read_bytes())
assert data[150000:150032] == bytes(32)
data[150000:150032] = key
marked.write_bytes(data)
inputs = [original, marked]
results = []
for i, path in enumerate(inputs):
    formal, actual = (out / f"{i}.{suffix}" for suffix in ["formal", "native"])
    digest = sha(path)
    terms = run([lean, "-DwarningAsError=true", "--run", here / "Controls.lean", path, formal,
                 "live" if i else "absent"])
    run([a.editor.resolve(), "--force-rpath", "--set-rpath", "$ORIGIN/providers", "--output", actual, path])
    assert formal.read_bytes() == actual.read_bytes() and sha(path) == digest
    before, after = [run([a.scanner.resolve(), f, nix_name]).splitlines() for f in [path, actual]]
    assert before == [nix_name] and after == ([nix_name] if i else [])
    results.append(dict(original=digest, emitted=sha(actual), terms=terms.splitlines(),
                        before=before, after=after, bytes=actual.stat().st_size))
record = dict(editor=sha(a.editor), scanner=sha(a.scanner), build=build, cases=results)
(out / "receipt.json").write_text(json.dumps(record, indent=2) + "\n")
