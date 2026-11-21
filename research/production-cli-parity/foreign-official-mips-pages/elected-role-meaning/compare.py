"""Replay the production CLI on git-pinned grow, alias, refusal and replacement cases."""
import argparse
import ast
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

p = argparse.ArgumentParser()
for k in ("repo", "baseline", "candidate", "result"):
    p.add_argument("--" + k, required=True, type=Path)
a = p.parse_args()
def blob(rev, name):
    return subprocess.check_output(["git", "-C", a.repo, "show", rev + ":" + name])
sha = lambda b: hashlib.sha256(b).hexdigest()
base = "research/production-cli-parity/foreign-official-mips-pages/"
fixture = gzip.decompress(blob("471decca", base + "version-filename-origin/source.gz"))
prefix = base + "versioned-growth-bbfc/"
# Reuse the independently archived generator's pure mod function.
tree = ast.parse(blob("c994b4d4", prefix + "focus.py"))
mod_node, = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "mod"]
scope = {"struct": struct}
exec(compile(ast.Module([mod_node], []), "focus.py", "exec"), scope)
mod = scope["mod"]
old = json.loads(blob("c994b4d4", prefix + "focus.json"))
expected = {r["case"]: r.get("outputSHA") for r in old["cases"] if r["editor"] == "candidate"}
rows = [("ordinary-growth", fixture, ["--set-rpath", "$ORIGIN/libss"]),
        ("growth13", fixture, ["--force-rpath","--set-rpath","$ORIGIN/libss"])]
for name,kind,layer in [("provider-alias","provider","both"),("provider-loaded","provider","loaded"),
                        ("provider-linked","provider","linked"),("aux-alias","aux","both")]:
    rows.append((name,mod(fixture,kind,layer),["--force-rpath","--set-rpath","$ORIGIN/libs"]))
gap = bytearray(fixture)
gap[0x7d8] = 1
rows.append(("occupied-gap",bytes(gap),["--force-rpath","--set-rpath","$ORIGIN/libss"]))
other = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/original-occurrence-success/fixtures/"
for name in ("operative","zero"):
    data = gzip.decompress(blob("ed20fbd1", other + name + ".elf.gz"))
    rows.append((name,data,["--replace-needed","libchoice.so","other.so"]))

report = {"binaries": {"baseline": sha(a.baseline.read_bytes()),"candidate": sha(a.candidate.read_bytes())},"cases": {}}
with tempfile.TemporaryDirectory() as td:
    for name, data, flags in rows:
        src, dest = (Path(td)/f for f in ("original","output"))
        src.write_bytes(data)
        observations = []
        for exe in (a.baseline, a.candidate):
            dest.write_bytes(b"sentinel")
            r = subprocess.run([exe,*flags,"--output",dest,src],capture_output=True)
            assert src.read_bytes() == data
            out = dest.read_bytes()
            assert r.returncode == 0 or out == b"sentinel"
            observations.append({"status":r.returncode,"stdout":r.stdout.hex(),
                                 "stderr":r.stderr.decode(),"output":sha(out)})
        assert observations[0] == observations[1]
        obs = observations[1]
        if name in expected:
            assert (obs["output"] if obs["status"] == 0 else None) == expected[name]
        report["cases"][name] = dict(flags=flags,source=sha(data),**obs)
a.result.write_text(json.dumps(report,indent=2)+"\n")
