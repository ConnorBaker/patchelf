"""Rebuild the selected command and both query stages, then kernel-check and run the GNU packages."""
import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from cases import check

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("publication", HERE.parents[1] / "replay.py")
public = importlib.util.module_from_spec(spec)
spec.loader.exec_module(public)
GEOMETRY = "6e1ed99b38031764d8ea35d2545f518151ac10ca8f8d9ccaf7c7285e00f3a4dd"
NUMERIC = "26aedc6a15c54f3d73ed51af1ffa1eb1db7e84c5ca577dd9c93fd9835583a70d"


def build(stage, full_suite):
    editor = stage / "editor"
    editor.mkdir()
    public.run("tar", "-xf", "-", "-C", editor, input=public.git(public.ROOT, "archive", public.POSIX + ":editor"))
    native = editor / ".lake/build/bin/patchelf"
    for patch, expected in ((None, public.POSIX_NATIVE), (HERE.parent/"demand.patch", GEOMETRY),
                            (HERE/"operands.patch", NUMERIC)):
        if patch:
            public.run("patch", "-s", "-p1", "-i", patch, cwd=editor)
        public.run("lake", "build", "patchelf", cwd=editor)
        assert public.digest(native) == expected
        if not patch:
            shutil.copy2(native, stage/"selected")
    public.run("./proofs/check", cwd=editor)
    env = os.environ | {"LEAN_PATH": str(stage)+":"+str(editor/".lake/build/lib/lean")}
    batteries = Path.home() / "Packages/mathlib4/.lake/packages/batteries"
    library = ["Batteries/Lean/LawfulMonad", "Batteries/Tactic/OpenPrivate"]
    for module in library:
        dest = stage / (module+".lean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(public.git(batteries,"show",public.BATT+":"+module+".lean"))
    shutil.copyfile(HERE.parents[4]/"no-clobber/owner-move/source-proof/Frame.lean", stage/"Frame.lean")
    shutil.copyfile(HERE.parent/"Local.lean", stage/"Local.lean")
    laws = ["GeneralNumeric", "GeneralCheck", "FieldExact", "GeneralAudit"]
    for module in laws:
        shutil.copyfile(HERE/(module+".lean"),stage/(module+".lean"))
    for module in [*library, "Frame", "Local", *laws]:
        public.run("lean","-j1","-DwarningAsError=true","-o",module+".olean",module+".lean",cwd=stage,env=env)
    public.run("leanchecker","--fresh","GeneralAudit",cwd=stage,env=env)
    (stage/"install").mkdir()
    check(stage/"install",stage,stage/"selected",native)
    if full_suite:
        suite = stage/"suite"
        public.run("sh","-eu",public.ROOT/"research/production-cli-parity/prepare.sh",public.ROOT,suite)
        work = suite/"build"
        shutil.copytree(work/"tests",stage/"original-tests")
        outcomes = []
        for i, subject in enumerate((stage/"selected",native)):
            if i:
                (work/"tests").rename(work/"previous-tests")
                shutil.copytree(stage/"original-tests",work/"tests")
            cmd = work/"src/patchelf"
            shutil.copyfile(subject,cmd)
            cmd.chmod(0o755)
            subprocess.run(["make","-j1","check"],cwd=work,env=os.environ|{"LC_ALL":"C","PATH":"/usr/bin:/bin"})
            assert hashlib.sha256(cmd.read_bytes()).digest()==hashlib.sha256(subject.read_bytes()).digest()
            outcomes.append({p.name:p.read_bytes() for p in (work/"tests").glob("*.trs")})
        assert len(outcomes[0])==74 and outcomes[0]==outcomes[1]


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--automake",action="store_true")
    with tempfile.TemporaryDirectory(prefix="patchelf-numeric-query-") as work:
        build(Path(work),parser.parse_args().automake)
