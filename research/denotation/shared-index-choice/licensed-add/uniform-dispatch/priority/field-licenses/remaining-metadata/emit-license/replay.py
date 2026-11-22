"""Rebuild the compiler-substituted span license on the exact nearest-first ordinary ADD."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

here = Path(__file__).resolve().parent
assignment = here.parent / "assignment"
field = assignment.parents[1]
repo = next(p.parent for p in here.parents if p.name == "research")
ledger = json.loads(gzip.decompress((here / "bindings.json.gz").read_bytes()))
ap = argparse.ArgumentParser(description=__doc__)
for name in ("sdk", "product9d01", "original", "provider"):
    ap.add_argument(name, type=lambda arg: Path(arg).resolve())
a = ap.parse_args()
verify = lambda p, h: hashlib.sha256(p.read_bytes()).hexdigest() == h
with tempfile.TemporaryDirectory(prefix="add-licensed-spans-") as temp:
    d = Path(temp); product = d / "product"; proof = d / "proof"; proof.mkdir()
    env = os.environ | {"LEAN_PATH": f"{proof}:{product}", "PATH": f"{a.sdk}:{os.environ['PATH']}"}
    for n,r in ledger["base"].items():
        if n in ("AnySuccess","Whole"): continue
        key = Path(*n.split("."))
        for ext,h in {".lean":r["source"], **r["facets"]}.items():
            src = a.product9d01 / key.with_suffix(ext)
            assert verify(src,h), (n,ext)
            if n in ledger["patched"] and ext != ".lean": continue
            target = product / key.with_suffix(ext);target.parent.mkdir(exist_ok=True,parents=True)
            if n in ledger["patched"]: shutil.copyfile(src,target)
            else:
                try: os.link(src.resolve(),target)
                except OSError: shutil.copyfile(src,target)
    before = (product/"Patchelf/Elf/BootstrapPrefix.lean").read_text()
    (d/"version").write_bytes(sp.check_output(["git","-C",repo,"show",ledger["original"]+":version"]))
    sp.run(["patch","-s","-p1","-i",here/"csimp.patch"],cwd=product,check=True)
    only, = (repo/"research").rglob("scheduled-emission/AnySuccess.lean")
    shutil.copyfile(only,proof/"AnySuccess.lean");shutil.copyfile(assignment/"Whole.lean",proof/"Whole.lean")
    for n in ("Patchelf.Elf.BootstrapPrefix","Patchelf.CLI.Flags","Patchelf.Main","AnySuccess","Whole"):
        work = product if n.startswith("Patchelf.") else proof;key=Path(*n.split("."))
        sp.run([a.sdk/"lean","-DwarningAsError=true","-o",key.with_suffix(".olean"),key.with_suffix(".lean")],env=env,cwd=work,check=True)
        row=ledger["patched"][n]
        for ext,h in {".lean":row["source"],**row["facets"]}.items(): assert verify(work/key.with_suffix(ext),h),(n,ext)
    old = before[before.index("def prepare ("):before.index("def Assignment.finish")]
    (proof/"Old.lean").write_text("import Patchelf.Elf.BootstrapPrefix\nopen Patchelf Elf ClassView StoredNeeded\nnamespace BootstrapPrefix\n"+old.replace("def prepare (","def frozenPrepare (",1)+"theorem spec_unfolds : prepare = frozenPrepare := rfl\nend BootstrapPrefix\n#print axioms BootstrapPrefix.SpanLicense.licensed_eq\n#print axioms BootstrapPrefix.spec_unfolds\n")
    sp.run([a.sdk/"lean","-DwarningAsError=true","-o","Old.olean","Old.lean"],env=env,cwd=proof,check=True)
    for n in ("Whole","Old"): sp.run([a.sdk/"leanchecker","--fresh",n],env=env,cwd=proof,check=True)
    edges=sp.check_output([a.sdk/"lean","-DwarningAsError=true","--run",here/"Edges.lean"],env=env,text=True)
    assert edges == (here/"edges.txt").read_text()
    actual=json.loads(sp.check_output([sys.executable,"-B",assignment/"cases.py",a.sdk/"lean",product,a.original,a.provider]))
    assert actual == json.loads(gzip.decompress((assignment/"controls.json.gz").read_bytes()))["selected"]
    prior=json.loads(sp.check_output([sys.executable,"-B",field/"cases.py",a.sdk,product,a.original,a.provider]))
    assert prior == json.loads((field/"results.json").read_bytes())
    print("Checked definitionally equal prepare, the existing finish theorem, eight span boundaries, fourteen GNU command results, and the nine prior GNU/Nix results.")
