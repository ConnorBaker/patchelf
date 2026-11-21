"""Extend the parent replay in its temporary directory after fresh view proofs compile."""
import gzip
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
repo = next(d for d in here.parents if (d / ".git").exists())
parent = here.parent.parent
audit = "f6078cc51e63d6708746ed80eef8ce86fa8d1f93"
ref = (here.parent / "relocation-forward").relative_to(repo)
source_commit = "54d9feeae8cf00203810a2b38f60bb3a05eb5a51"
bindings = json.loads((here / "bindings.json").read_text())
claims = json.loads((here / "results.json").read_text())
completed = set()
def blob(rev, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{rev}:{path}"])
def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
reused = json.loads(blob(audit, ref / "reuse.json"))
def module(name):
    if name not in bindings or name in completed:
        return
    record = bindings[name]
    for dep in record["imports"]:
        module(dep)
    file = Path(name + ".lean")
    if (here / file).exists():
        file.write_bytes((here / file).read_bytes())
    elif name in {"ReviewFinish", "OriginalCases"}:
        base = Path("Review.lean" if name == "ReviewFinish" else "SoleCases.lean")
        if name == "OriginalCases":
            base.write_bytes(blob(audit, ref / "source" / base.name))
        run("patch", "--quiet", "-o", str(file), str(base), str(here / (name + ".patch")))
    elif name in {"Arithmetic", "DebugWord", "Scalar"}:
        file.write_bytes(blob(source_commit, (parent / file).relative_to(repo)))
    elif name in reused["sources"]:
        data = blob(reused["commit"], reused["sources"][name])
        if name in reused["importRewrite"]:
            old, new = reused["importRewrite"][name]
            data = data.replace(old.encode(), new.encode(), 1)
        file.write_bytes(data)
    else:
        file.write_bytes(blob(audit, ref / "source" / file.name))
    assert digest(file) == record["source"], name
    if record["artifact"]:
        run("lean", "-DwarningAsError=true", "-o", name + ".olean", file.name)
        assert digest(file.with_suffix(".olean")) == record["artifact"], name
        run("leanchecker", name)
    completed.add(name)
for root in ["ReviewFinish", "OriginalCases", "ProviderScrub"]:
    module(root)
provider = Path("provider.elf")
provider.write_bytes(gzip.decompress(blob(source_commit, "research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/libfoo.gz")))
for case, program, source in [("free","ReviewFinish","free.elf"), ("occupied","ReviewFinish","occupied.elf"),
                              ("scrub","ProviderScrub",provider), ("original","OriginalCases",provider)]:
    actual = run("lean", "-DwarningAsError=true", "--run", program+".lean", source, capture_output=True, text=True)
    assert actual.stdout.splitlines() == claims["cases"][case], (case, actual.stdout)
for source, expected in claims["sources"].items():
    assert digest(Path(source)) == expected, source
print("Replayed both repaired executable images and both original-to-output provider relocation proofs.")
