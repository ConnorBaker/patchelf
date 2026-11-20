"""Check the literal source qualifier and execute its ordinary RPATH identity and distinguishing controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for n in ["sdk", "same-imports", "f8-imports", "editor", "out"]:
    p.add_argument("--"+n, type=Path, required=True)
p.add_argument("--case", action="append", nargs=3, metavar=("SOURCE", "TEXTFILE", "PROFILE"),
               choices=None, required=True)
a = p.parse_args()
out = a.out.resolve()
out.mkdir(parents=True, exist_ok=False)
here = Path(__file__).resolve().parent
sdk = a.sdk.resolve() / "bin"
env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"],
           LEAN_PATH=os.pathsep.join(map(str, [out, a.same_imports.resolve(), a.f8_imports.resolve()])))
def run(argv):
    return subprocess.run(argv, env=env, text=True, check=True, capture_output=True).stdout

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

receipt = {"editor": sha(a.editor), "proof": {}, "cases": []}
for name in ["NominalIdentity", "SameSource", "SameCommand", "TruePublic"]:
    src, obj = here/(name+".lean"), out/(name+".olean")
    log = run([sdk/"lean", "-DwarningAsError=true", "--root="+str(here), "-o", obj, src])
    receipt["proof"][name] = [sha(src), sha(obj), log.strip()]
run([sdk/"leanchecker", "TruePublic"])
for i, (src, textfile, profile) in enumerate(a.case):
    src = Path(src).resolve()
    textfile = Path(textfile).resolve()
    digest = sha(src)
    log = run([sdk/"lean", "-DwarningAsError=true", "--run", here/"IdentityCases.lean", textfile, src])
    raw = textfile.read_text()
    dest = out/str(i)
    run([a.editor.resolve(), "--force-rpath", "--set-rpath", raw, "--output", dest, src])
    assert sha(src) == digest
    if profile == "identity":
        assert '"admitted", "admitted"' in " ".join(log.split()) and sha(dest) == digest, log
    elif profile == "mixed":
        assert '"admitted",' in log and 'original linked and mapped' in log and sha(dest) != digest, log
    elif profile == "changed":
        assert 'original nominal RPATH' in log and sha(dest) != digest, log
    else:
        raise ValueError(profile)
    receipt["cases"].append(dict(source=src.name, original=digest, requested=raw, profile=profile,
                                 output=sha(dest), bytes=dest.stat().st_size, sourceCheck=log.strip()))
(out/"receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
