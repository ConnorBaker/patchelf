"""Bind the staged version reader to the published REPLACE certificate and audit migration."""
import argparse
from hashlib import sha256
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
VERS = HERE.parent
BASE = VERS.parent / "operand-source"
REPO = next(p for p in HERE.parents if (p/"editor/proofs").is_dir())
NAMES = ["bfd", "bfd-stripped", "gold", "gold-stripped"]


def compare(basis, work, batteries):
    ed, old = basis/"editor", basis/"proof"
    proof = work/"proof"
    shutil.copytree(old, proof)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[proof,ed/".lake/build/lib/lean",batteries/".lake/build/lib/lean"])))
    def run(argv, **kw):
        return subprocess.run(argv, check=True, cwd=proof, env=env, **kw)
    def build(name):
        f = name.replace(".", "/")
        run(["lean", "-DwarningAsError=true", "-DmaxHeartbeats=1500000", "-o", f+".olean", f+".lean"])
    def copy(src):
        shutil.copy2(src, proof/src.name)

    assert sha256((ed/"Editor/Dynamic.lean").read_bytes()).hexdigest() == "815e6062ac4a4ea2deba3f5c2f7602f39b9e6785ed16b4223ea004cbc0b27482"
    for name in ["Versions", "Dynamic"]:
        shutil.copy2(ed/("Editor/"+name+".lean"), proof/("Editor/"+name+".lean"))
        build("Editor."+name)
    text = (HERE/"Whole.lean").read_text()
    hist = text[:text.index("private theorem versionTrace")].replace("import Admission","import Evaluation")
    (proof/"Historical.lean").write_text(hist+"end VersionPermission\n#print axioms VersionPermission.product\n")
    build("Historical")

    original = (ed/"Editor/Versions.lean").read_text()
    (proof/"Legacy.lean").write_text(original.replace("Editor.Versions", "Editor.LegacyVersions"))
    stage = work/"patch"
    (stage/"editor/Editor").mkdir(parents=True)
    shutil.copy2(ed/"Editor/Versions.lean",stage/"editor/Editor/Versions.lean")
    subprocess.run(["patch","--batch","--fuzz=0","-p1","-i",VERS/"staged.patch"],cwd=stage,check=True)
    shutil.copy2(stage/"editor/Editor/Versions.lean",proof/"Editor/Versions.lean")
    for name in ["Versions","Dynamic"]:
        build("Editor."+name)
    for p in HERE.glob("*.lean"):copy(p)
    for name in ["Evaluation","Optic","Sites","Compat"]:copy(VERS/(name+".lean"))
    (proof/"CompleteStaged.lean").write_text("import Audit\nimport Finite\n#print axioms Resident.sourceFile\n#print axioms Resident.packageFile\n")
    (proof/"Comparison.lean").write_text("import Whole\nimport SameDomain\nimport CompleteStaged\n")
    compiled={"Editor.Dynamic","Editor.Versions"}
    def graph(name):
        if name in compiled:return
        f=proof/(name.replace(".","/")+".lean")
        if not f.is_file():return
        for line in f.read_text().splitlines():
            if line.startswith("import "):
                for dep in line.split()[1:]:graph(dep)
        build(name)
        compiled.add(name)
    graph("CompleteStaged")
    lines = lambda p:len(p.read_bytes().splitlines())
    product = sum(map(lines,[ed/"Main.lean",*(ed/"Editor").rglob("*.lean")])) + 7
    total = product + sum(lines(proof/(n+".lean")) for n in compiled if "." not in n and n not in {"Audit","CompleteStaged","Fixture"})
    print("Matched product tree and public finite endpoint",product,total,flush=True)
    assert (product,total)==(4583,6831)
    graph("Comparison")
    run(["leanchecker","--fresh","Comparison"])
    packages=work/"packages"
    shutil.copytree(basis/"independent",packages,symlinks=True)
    for name in NAMES:
        out=packages/(name+".out")
        if not out.exists():
            run([ed/".lake/build/bin/patchelf","--replace-needed","source-data.so","otherABI.so","--output",out,packages/(name+".so")])
    env["PKG_LAW_INPUTS"]=str(packages)
    for name in ["Run","Rebound"]:build(name)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--basis",type=Path,help="Existing materialized operand-source/replay.py working directory")
    ap.add_argument("--batteries",type=Path,default=REPO/"editor/proofs/.lake/packages/batteries")
    args=ap.parse_args()
    with TemporaryDirectory(prefix="patchelf-success-permits-") as tmp:
        work=Path(tmp)
        basis=args.basis.resolve() if args.basis else work/"baseline"
        if not args.basis:
            basis.mkdir()
            spec=importlib.util.spec_from_file_location("public_operand_replay",BASE/"replay.py")
            prior=importlib.util.module_from_spec(spec);spec.loader.exec_module(prior)
            prior.replay(basis,args.batteries.resolve(),False)
        compare(basis,work,args.batteries.resolve())
