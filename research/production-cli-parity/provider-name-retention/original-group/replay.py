"""Compare the original and successor normal entrypoints on one verified 6a VM prefix."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
from generate import ARCHIVE, generate

p = argparse.ArgumentParser()
for arg in ("repo", "sdk", "donor"):
    p.add_argument("--"+arg, required=True, type=Path)
a = p.parse_args()
here = Path(__file__).resolve().parent
repo, sdk, donor = [x.resolve() for x in (a.repo, a.sdk, a.donor)]
pin = "b373e15d4230cfea1f39afddb2dc28ffac3fc745"
prior, packet = ARCHIVE.split(":")
packet = str(Path(packet).parent)
mods = ["Patchelf.Elf.MixedPathSpelling", "Patchelf.CLI.Flags", "Patchelf.Main"]

def show(ref):
    return subprocess.check_output(["git","-C",repo,"show",ref])

def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def lean(prefix, directory, *args, manifest=None):
    env = dict(os.environ, LEAN_PATH=str(prefix), PATH=str(sdk)+os.pathsep+os.environ["PATH"])
    if manifest:
        env["PROVIDER_CASES"] = str(manifest)
    return subprocess.check_output([sdk/"lean", *args], cwd=directory, env=env, stderr=subprocess.STDOUT)

with tempfile.TemporaryDirectory(prefix="original-roles-") as tmp:
    root = Path(tmp)
    for f in ("bind.py","grid.py","makecase.py","report.py","Batch.lean","Observe.lean"):
        (root/f).write_bytes(show(f"{prior}:{packet}/{f}"))
    sys.path.insert(0, str(root))
    from bind import changed
    from makecase import extra, manifest
    from report import report
    base = json.load(gzip.open(here/"parent-bindings.json.gz"))
    target = json.load(gzip.open(here/"selected-bindings.json.gz"))
    stage = root/"product"
    for name,row in base.items():
        f = Path(*name.split(".")).with_suffix(".lean")
        for ext,digest in {".lean":row["source"],".olean":row["artifact"],**row["facets"]}.items():
            source = donor/f.with_suffix(ext)
            assert sha(source) == digest, (name,ext)
            if name not in mods:
                dest = stage/f.with_suffix(ext)
                dest.parent.mkdir(parents=True,exist_ok=True)
                dest.symlink_to(source)
    (root/"version").write_bytes(show(pin+":version"))
    for name in mods:
        f = Path(*name.split(".")).with_suffix(".lean")
        (stage/f).parent.mkdir(parents=True,exist_ok=True)
        (stage/f).write_bytes(show(pin+":lean/"+str(f)))
        lean(stage,stage,"-DwarningAsError=true","-o",f.with_suffix(".olean"),f)
    assert changed(repo,sdk,stage,dict(base),pin)==target
    subprocess.run([sdk/"leanchecker","Patchelf.Main"],cwd=stage,
        env=dict(os.environ,LEAN_PATH=str(stage),PATH=str(sdk)+os.pathsep+os.environ["PATH"]),check=True)
    with tarfile.open(fileobj=io.BytesIO(show(ARCHIVE))) as archive:
        archive.extractall(root/"cases",filter="data")
    subprocess.run([sys.executable,root/"grid.py"],check=True)
    extra(root)
    for role,prefix,expected in [("six",donor,"cedcaaf90e55fb31c15363008cc6456f691366e92ff6ffb54492158e6b79560f"),
                                 ("final",stage,"f740e533d78b770ebeb747319ae29a3b813b707facbd3776469eab7c0f4d2731")]:
        work=root/role
        work.mkdir()
        generate(repo,work)
        assert sha(work/"coherent-29")=="e98ed1738515226447b8f204639c4c9e11c4bfc9c124e88f8591ae160611794f"
        assert lean(prefix,work,here/"Select.lean")== (here/f"select-{role}.log").read_bytes()
        assert sha(work/"coherent-29.actual")==expected
        if role=="final":
            assert sha(work/"partial-29.actual")=="49ead1b4cdef993cca1cf95a3742ce1f3db3ac9f944f3a2da65c4e9cea449082"
        stages=lean(prefix,work,here/"Stages.lean")
        print(role,stages.decode(),end="")
        assert sha(work/"coherent-29.stage")=="d8d9a4214822b1314bc0690da0146d670f8de443e6ff0c941d4b00ac4958a4b0"
        assert lean(prefix,work,here/"Boundary.lean")== (here/"boundary.log").read_bytes()
        manifest(root,role)
        tab=root/(role+".tsv")
        for name,args in [("grid",[root/"Batch.lean"]),("observe",["--run",root/"Observe.lean",tab])]:
            (root/(name+"-"+role+".log")).write_bytes(lean(prefix,root,*args,manifest=tab))
        assert report(root,role)==json.loads((here/"grid.json").read_text())
    print("PASS 144 modules, 337 direct bindings; six grouped and five layout controls, 51 existing commands per product.")
