"""Rebuild the original-origin proofs on a source-authenticated ordinary editor."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
COMPACT = HERE.parents[3]
REPO = COMPACT.parents[1]
REGISTRY = COMPACT / "resolution-note/repeat"
BASE = "18b26c3642f3080770eb446515201fa425719737"
CHANGES = {
    "Main.lean": "335bd2e87fa628a0f6e4a58fe9e36ab05e76c56b3205153daa24246a9e243e90",
    "Editor/Dynamic.lean": "b1635055096a943d1f2879960e9308000aa5fa11de87f64cea7565ebc309081c",
    "Editor/RetainedPath.lean": "2c687e67bc296bee93ca9184abacf4a184066ae0b971371da6070a3cd2a0e924",
}
NATIVE = "8f4bd938ce6dddbf415f90cafc837acf0cbf1d370c81d61f7aba5b66ca2bf481"
FIXTURES = {
    "guest": "4716c3b22d83208a014a73103d3182d9377f45a59c6c89236ffeb237c4e04cc2",
    "package.so": "c47f4175ab96c508bb4152263bfea7cac13427414df50c6cfd251a6e3b43d5ab",
}
release = runpy.run_path(str(REGISTRY / "replay.py"))["read_release"]("named-path-cache")

def checked(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"{path} differs from the measured source or binary")
    return data

def run(args, cwd, env=None):
    subprocess.run(args, cwd=cwd, env=env, check=True)

def prepare_old_clients(work):
    modules = ["OneInput", "Snapshot", "Published", "FlagFile", "ClearedWord", *release["additional_proofs"]]
    for name in modules[:3]:
        shutil.copyfile(REGISTRY / (name+".lean"), work / (name+".lean"))
    for patch in ["multi-input","clear-nodeflib","one-input"]:
        run(["patch","--batch","--fuzz=0","-s","Published.lean",REGISTRY / (patch+".patch")],work)
    shutil.copyfile(COMPACT / "package-options/FlagFile.lean",work / "FlagFile.lean")
    shutil.copyfile(COMPACT / "clear-version/ClearedWord.lean",work / "ClearedWord.lean")
    run(["patch","--batch","--fuzz=0","-s","-p1","-i",COMPACT / "raw-provider/component-split/file-proofs.patch"],work)
    for name in modules[:5]:
        path = work / (name+".lean")
        path.write_text(path.read_text().replace("if_true","ite_true").replace("if_false","ite_false"))
    for patch in release["client_patches"]:
        run(["patch","--batch","--fuzz=0","-s","-p0","-i",REGISTRY / patch],work)
    for name,source in release["additional_proofs"].items():
        shutil.copyfile(REGISTRY / source,work / (name+".lean"))
    for patch in release["final_client_patches"]:
        run(["patch","--batch","--fuzz=0","-s","-p0","-i",REGISTRY / patch],work)
    for name in modules:
        checked(work/(name+".lean"),release["proof_sources"][name])
    run(["patch","--batch","--fuzz=0","-s","-p0","-i",HERE/"file-mode.patch"],work)
    return modules

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batteries",type=Path,default=Path.home()/"Packages/mathlib4/.lake/packages/batteries")
    args = parser.parse_args()
    if release["sdk"] not in subprocess.check_output(["lean","--version"],text=True):
        raise ValueError("wrong SDK")
    with tempfile.TemporaryDirectory(prefix="patchelf-retained-proof-") as tmp:
        work = Path(tmp)
        with tempfile.TemporaryFile() as archive:
            subprocess.run(["git","archive",BASE,"editor"],cwd=REPO,stdout=archive,check=True)
            archive.seek(0)
            subprocess.run(["tar","-x"],cwd=work,stdin=archive,check=True)
        editor = work/"editor"
        patch=HERE.parents[1]/"nonresident-runpath/candidate.patch"
        checked(patch,"19d2f1049b2ed584e465a4beb6a1bf0b346b9bdad5d7e947ecd17aa076ebf3a5")
        run(["patch","--batch","--fuzz=0","-s","-p1","-i",patch],work)
        for name,digest in CHANGES.items():
            checked(editor/name,digest)
        run(["lake","build","patchelf",*release["targets"]],editor)
        exe = editor/".lake/build/bin/patchelf"
        checked(exe,NATIVE)
        for name in ["Batteries/Tactic/OpenPrivate",*release["proof_tools"]]:
            source = subprocess.check_output(["git","-C",args.batteries,"show",release["batteries"]+":"+name+".lean"])
            f=work/(name+".lean")
            f.parent.mkdir(parents=True,exist_ok=True)
            f.write_bytes(source)
        fixtures=work/"fixtures"
        fixtures.mkdir()
        runpy.run_path(str(HERE.parent/"fixtures.py"))["build"](fixtures)
        for name,digest in FIXTURES.items():
            raw=checked(fixtures/name,digest)
            (fixtures/(name+".utf8")).write_bytes(raw.decode("latin1").encode("utf8"))
        modules=prepare_old_clients(work)
        extra=["Frame","Join","Controls","Fixtures","Public","Applied"]
        for m in extra:
            shutil.copyfile(HERE/(m+".lean"),work/(m+".lean"))
        roots=["CommandLaw.build_same","CommandLaw.build_deferred","CommandLaw.noDefaultLib_existing",
               "CommandLaw.printBefore","selected_word","FirstProvider.first_shrink",*release["additional_roots"],
               "OldStorage.emit_keeps","original_named","Kept.sources_publish"]
        imports=["Published","FlagFile","ClearedWord","Editor.SearchPath.FirstProvider",*release["audit_imports"],
                 "Join","Applied","Controls"]
        (work/"Audit.lean").write_text("".join("import "+m+"\n" for m in imports)+
             "".join("#print axioms "+name+"\n" for name in roots))
        env=dict(os.environ, LEAN_PATH=str(work)+os.pathsep+str(editor/".lake/build/lib/lean"))
        for m in ["Batteries/Tactic/OpenPrivate",*release["proof_tools"],*modules,*extra]:
            run(["lean","-DwarningAsError=true","-o",m+".olean","./"+m+".lean"],work,env)
        audit=subprocess.check_output(["lean","-DwarningAsError=true","-o","Audit.olean","Audit.lean"],cwd=work,env=env,text=True)
        print(audit,end="",flush=True)
        expected=[f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in roots[:-1]]
        expected.append("'Kept.sources_publish' depends on axioms: [propext, Classical.choice, Quot.sound, Kept.computed._native.native_decide.ax_1_1✝]")
        if re.sub(r"\n +", " ", audit).splitlines() != expected:
            raise ValueError("unexpected proof axiom set")
        run(["leanchecker","--fresh","Audit"],work,env)
        (work/"Extract.lean").write_text('import Fixtures\ndef main : IO Unit := do\n'
             '  IO.FS.writeBinFile "guest.bin" Frozen.guest\n  IO.FS.writeBinFile "dso.bin" Frozen.dso\n')
        run(["lean","--run","Extract.lean"],work,env)
        for name,literal in [("guest","guest.bin"),("package.so","dso.bin")]:
            checked(work/literal,FIXTURES[name])
        run([sys.executable,"-B",HERE/"check-file.py",fixtures,exe],work)

if __name__=="__main__":
    main()
