"""Rebuild the three section-derived designs beside the selected command, then run the guests."""
from pathlib import Path
import hashlib
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
BASE = "0ad5df8efe9f3530282d68db2661a3a2695e5c35"
root,qemu = (Path(p).resolve() for p in sys.argv[1:])
with tempfile.TemporaryDirectory(prefix="patchelf-region-choices-") as tmp:
    w=Path(tmp)
    with tempfile.TemporaryFile() as stream:
        subprocess.run(["git","archive",BASE,"editor"],cwd=REPO,stdout=stream,check=True)
        stream.seek(0)
        subprocess.run(["tar","-xf","-"],cwd=w,stdin=stream,check=True)
    editor=w/"editor"
    natives=[]
    for phase in ["selected","regions","debug","mapped"]:
        if phase!="selected":
            subprocess.run(["git","apply",HERE/(phase+".patch")],cwd=w,check=True)
        targets=["patchelf"]+(["Editor.TerminalRow","Editor.SearchPath.FirstProvider"] if phase=="debug" else [])
        subprocess.run(["lake","build",*targets],cwd=editor,check=True)
        exe=w/phase
        shutil.copy2(editor/".lake/build/bin/patchelf",exe)
        assert hashlib.sha256(exe.read_bytes()).hexdigest() in (HERE/"results.log").read_text().splitlines()[len(natives)]
        natives.append(exe)
        if phase=="debug":
            subprocess.run([sys.executable,"-B",HERE/"proofs.py",editor/".lake/build/lib/lean"],check=True)
    subprocess.run([sys.executable,"-B",HERE/"check.py",*natives,root,qemu],check=True)
