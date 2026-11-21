"""Run on the recorded public 678 field-image compiler prefix, with Prior and ImageLaw built."""
import gzip
import hashlib
import json
import subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
repo = next(d for d in here.parents if (d / ".git").exists())
pins = json.loads((here / "bindings.json").read_text())
claims = json.loads((here / "results.json").read_text())
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)
def git_source(path):
    return subprocess.check_output(["git", "-C", repo, "show", claims["base"] + ":" + str(path)])
done = set()
def build(n):
    if n in done:
        return
    f = Path(n + ".lean")
    if n == "Scalar":
        f.write_bytes(git_source((here.parent.parent / f).relative_to(repo)))
        expected = json.loads((here.parent / "observers/bindings.json").read_text())[n]
    elif n not in pins:
        return
    else:
        expected = pins[n]
        f.write_bytes((here / f).read_bytes())
    for dep in expected["imports"]:
        build(dep)
    assert sha(f) == expected["source"], n
    if expected["artifact"]:
        run("lean","-DwarningAsError=true","-o",n + ".olean",f)
        assert sha(f.with_suffix(".olean")) == expected["artifact"], n
    done.add(n)
for root in ["OldGeometry","Compare","CompletedCases","Fixtures"]:
    build(root)
for proof in ["PreparedSource","Production","OldGeometry"]:
    run("leanchecker", proof)
provider = Path("provider.elf")
provider.write_bytes(gzip.decompress(git_source("research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/libfoo.gz")))
run("lean", "-DwarningAsError=true", "--run", "Fixtures.lean", provider)
controls = []
for tag, r in claims["outputs"].items():
    f = Path(r["source"])
    assert sha(f) == r["sourceSha256"], tag
    dest = Path(tag + ".published")
    result = run("lean","-DwarningAsError=true","--run","Compare.lean",f,r["request"],dest,capture_output=True,text=True)
    assert result.stdout.splitlines() == [r["control"]], (tag, result.stdout)
    assert sha(dest) == r["outputSha256"] and dest.stat().st_size == r["outputBytes"], tag
    if tag in {"free", "occupied"}:
        check = run("lean","-DwarningAsError=true","--run","CompletedCases.lean",f,capture_output=True,text=True)
        controls.extend(check.stdout.splitlines())
assert controls == claims["admissibility"]
print("Replayed source-qualified placement, two withdrawn source referents and all four literal outputs.")
