"""Check the general source theorem and GNU controls at the exact ordinary release."""
from pathlib import Path
import hashlib
import os
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[4]
BASE="934a2474ae45b8ead35bec66cdc7a4ca5c4986ca"
BINARY="208b90acb9236319d60e2d6b4a8709e84b9d8fbbb8f67c3ca720b420bbad6b71"
FRAME=HERE.parents[2]/"shared-path-inventory/no-clobber/owner-move/source-proof/Frame.lean"
BATTERIES="4af7237d146261353907b06a01b6f3fc06cfa067"
tools=runpy.run_path(str(HERE/"controls.py"))
with tempfile.TemporaryDirectory(prefix="patchelf-in-load-proof-") as tmp:
    work=Path(tmp)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git","archive",BASE,"editor"],cwd=REPO,stdout=archive,check=True)
        archive.seek(0)
        subprocess.run(["tar","-x"],cwd=work,stdin=archive,check=True)
    editor=work/"editor"
    subprocess.run(["lake","build","patchelf"],cwd=editor,check=True)
    exe=editor/".lake/build/bin/patchelf"
    assert hashlib.sha256(exe.read_bytes()).hexdigest()==BINARY
    tool="Batteries/Tactic/OpenPrivate"
    (work/(tool+".lean")).parent.mkdir(parents=True)
    batteries=Path(sys.argv[1]) if len(sys.argv)>1 else Path.home()/"Packages/mathlib4/.lake/packages/batteries"
    (work/(tool+".lean")).write_bytes(subprocess.check_output(["git","-C",batteries,"show",BATTERIES+":"+tool+".lean"]))
    env=dict(os.environ,LEAN_PATH=str(work)+os.pathsep+str(editor/".lake/build/lib/lean"))
    shutil.copyfile(FRAME,work/"Frame.lean")
    modules=["Fits","Fresh","PageMode","Readback","Original","Actual"]
    for m in modules: shutil.copyfile(HERE/(m+".lean"),work/(m+".lean"))
    for m in [tool,"Frame",*modules]:
        out=subprocess.run(["lean","-DwarningAsError=true","-o",m+".olean",m+".lean"],cwd=work,env=env,
                           text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(out.stdout,end="",flush=True)
        out.check_returncode()
        if m=="Original":
            assert out.stdout.strip()=="'ExistingLoad.original_add_stage' depends on axioms: [propext, Classical.choice, Quot.sound]"
    subprocess.run(["leanchecker","--fresh","Original"],cwd=work,env=env,check=True)
    d=work/"packages"; d.mkdir()
    probe=tools["make_inputs"](d)
    files=[Path("packages")/(c+".so") for c in tools["CASES"]]
    output=subprocess.check_output(["lean","--run","Actual.lean",*files],cwd=work,env=env,text=True)
    print(output,end="",flush=True)
    assert [l.split("all source facts=")[1] for l in output.splitlines()]==["true","false","true","false","true","true"]
    tools["check_command"](d,exe,probe)
