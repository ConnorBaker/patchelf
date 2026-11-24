"""From the release's authenticated materialization, compare the exact file-action proofs."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
RELEASE = "fixed-sh-sparc"
BASE = ["OneInput","Snapshot","Published","FlagFile","ClearedWord","NoSort","ClearFile","Warning","AbiFile"]
CHANGED = {
    "wp": ["WPBridge","Snapshot","Published","Warning"],
    "continuation": ["OneInput","FlagFile","ClearFile","Published","Warning","AbiFile"],
    "filename": ["OneInput","Published","FlagFile","ClearFile","Warning","AbiFile"],
    "changed": ["FlagFile"],
}
EXPECTED = {
    "wp": (485,20456008), "wp-lite": (485,20456040), "continuation": (453,20272040), "filename": (451,12482032),
    "changed": (449,20313352), "combined": (448,12480952),
}
TYPES = "c25dccb8bc48719fb75bb76007d14e8410f671103cc57fbd157a4158cafacdbf"

def compare(mode, work, env, kernel):
    audit = (work/"Audit.lean").read_text()
    lines = audit.splitlines()
    roots = [line.split()[-1] for line in lines if line.startswith("#print axioms")]
    type_audit = ("import Lean\n" + "\n".join(s for s in lines if s.startswith("import ")) +
        "\nopen Lean Meta\nrun_meta do\n  for n in [" + ", ".join(chr(96)*2+r for r in roots) +
        '] do\n    let ci ← getConstInfo n\n    logInfo m!"{n}: {repr ci.type}"\n')
    with tempfile.TemporaryDirectory(prefix="file-action-",dir=work) as scratch:
        stage=Path(scratch)
        e=dict(env,LEAN_PATH=str(stage)+os.pathsep+env["LEAN_PATH"])
        run=lambda *args,**kw: subprocess.run(args,cwd=stage,env=e,check=True,**kw)
        for m in BASE:
            shutil.copyfile(work/(m+".lean"),stage/(m+".lean"))
        policies=["filename","changed"] if mode=="combined" else ["wp" if mode=="wp-lite" else mode]
        for policy in policies:
            run("patch","--batch","--fuzz=0","-s","-p1","-i",str(HERE/(policy+".patch")))
        if mode=="wp-lite":
            bridge=stage/"WPBridge.lean"
            bridge.write_text(bridge.read_text().replace("import Std.Do\n","import Std.Do.Triple.Basic\n"))
        modules=CHANGED["filename"] if mode=="combined" else CHANGED[policies[0]]
        for module in modules:
            run("lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",module+".olean",module+".lean")
        if mode in ("wp","wp-lite"):
            run("lean","-DwarningAsError=true",str(HERE/"SpecProbe.lean"))
        (stage/"Audit.lean").write_text(audit)
        axioms=run("lean","-DwarningAsError=true","-o","Audit.olean","Audit.lean",capture_output=True,text=True).stdout
        assert axioms.splitlines()==[f"'{r}' depends on axioms: [propext, Classical.choice, Quot.sound]" for r in roots]
        (stage/"TypeAudit.lean").write_text(type_audit)
        types=run("lean","-DwarningAsError=true","TypeAudit.lean",capture_output=True).stdout
        assert hashlib.sha256(types).hexdigest()==TYPES
        names=BASE+(["WPBridge"] if mode in ("wp","wp-lite") else [])
        def facet(m):
            return (stage if (stage/(m+".olean")).exists() else work)/(m+".olean")
        lines=sum(len((stage/(m+".lean")).read_bytes().splitlines()) for m in names)
        size=sum(facet(m).stat().st_size for m in names)
        assert (lines,size)==EXPECTED[mode], (mode, lines, size)
        if kernel:
            run("leanchecker","--fresh","Audit")
        print(mode,"external lines",lines,"whole Lean",3558+665+lines,"proof interfaces",size,flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=[*EXPECTED,"all"])
    parser.add_argument("--kernel",action="store_true")
    args=parser.parse_args()
    def after(work,env,lib):
        for mode in EXPECTED if args.mode=="all" else [args.mode]:
            compare(mode,work,env,args.kernel)
    sys.argv=["replay.py","--release",RELEASE]+(["--kernel"] if args.kernel else [])
    runpy.run_path(str(PARENT/"replay.py"))["main"](after)
