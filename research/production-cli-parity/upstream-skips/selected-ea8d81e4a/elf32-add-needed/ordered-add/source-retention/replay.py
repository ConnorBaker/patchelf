"""Replay original object/import retention against the ordered-add 8e direct-compiler graph."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
product, sdk = (Path(x).resolve() for x in sys.argv[1:])
repo = Path(sp.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
def git(rev, path):
    return sp.check_output(["git", "-C", repo, "show", rev + ":" + path])
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def facets(src):
    return {e: sha(src.with_suffix(e)) for e in (".olean", ".olean.private", ".olean.server", ".ir")
            if src.with_suffix(e).exists()}
rows = json.loads(gzip.decompress((here.parent / "selected.gz").read_bytes()))
for name, row in rows.items():
    src = product.joinpath(*name.split(".")).with_suffix(".lean")
    assert sha(src) == row["source"] and facets(src) == row["facets"], name
    assert all(rows[k]["facets"][".olean"] == h for k, h in row["direct"].items()), name
expected = json.loads(gzip.decompress((here / "upper.gz").read_bytes()))
with tempfile.TemporaryDirectory(prefix="needed-values-") as tmp:
    w = Path(tmp)
    recover = git("2fdd9b709", "research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-c326/sources.py")
    (w/"sources.py").write_bytes(recover)
    sp.run([sys.executable, w/"sources.py", repo, w], check=True)
    env = dict(os.environ, LEAN_PATH=str(w)+os.pathsep+str(product), PATH=str(sdk)+os.pathsep+os.environ["PATH"])
    done = set()
    def build(n):
        if n in done or n in rows:
            return
        row = expected[n]
        for dep in row["direct"]:
            build(dep)
        src = w/(n+".lean")
        if n == "AddTrial":
            src.write_bytes(git("f62c50322", "lean/Patchelf/Elf/OrderedAdd.lean"))
            sp.run(["patch", "-s", src, here/"prepare-layout.patch"], check=True)
        else:
            source = here/src.name if (here/src.name).is_file() else w/"joined"/src.name
            shutil.copyfile(source, src)
        assert sha(src) == row["source"], n
        cmd = [sdk/"lean", "--deps", src.name]
        deps = sp.check_output(cmd, cwd=w, env=env, text=True).splitlines()
        actual = {}
        for f in map(Path, deps):
            if not f.is_absolute():
                f = w/f
            base = product if f.is_relative_to(product) else w if f.is_relative_to(w) else None
            if base:
                actual[".".join(f.relative_to(base).with_suffix("").parts)] = sha(f)
        assert actual == row["direct"], n
        sp.run([sdk/"lean", "-DwarningAsError=true", "-o", n+".olean", src.name], cwd=w, env=env, check=True)
        assert facets(src) == row["facets"], n
        done.add(n)
    for root in ["AddRetained", "AcquiredValues", "AddTrial"]:
        build(root)
        sp.run([sdk/"leanchecker", root], cwd=w, env=env, check=True)
    inputs = w/"inputs"
    inputs.mkdir()
    with tarfile.open(here.parent.parent/"fixtures.tar.gz") as tar:
        for name in ("ordinary", "large", "libfoo.so", "libbar.so"):
            (inputs/name).write_bytes(tar.extractfile("lld/"+name).read())
    for name in ["place", "compact", "controls", "watch_nobits", "bounds"]:
        shutil.copyfile(here.parent/(name+".py"), w/(name+".py"))
        sp.run([sys.executable, w/(name+".py")], cwd=w, check=True)
    data = w/"data"
    data.mkdir()
    cases = ["ordinary","large","watch","nobits"] + ["boundary-"+x for x in ("before","first","changed","last","end")]
    for n in cases:
        shutil.copyfile((inputs if n in ("ordinary","large") else w)/n, data/n)
    log = sp.check_output([sdk/"lean", "--run", here/"Cases.lean", *["data/"+n for n in cases]], text=True, cwd=w, env=env)
    assert log == (here/"comparisons.log").read_text(), log
    print("Three kernels and eighteen paired layout/observation controls passed")
