"""Rehydrate the frozen product commit in this project object database without moving a ref."""
import os
from pathlib import Path
import subprocess as sp
import tempfile

here=Path(__file__).resolve().parent
repo=here.parents[2]
parent="fabc9946909fcef9f580669727a660fcfb23b0ac"
wanted="11dda6d8ac0bb863cc4a9fa01ee8f979331a822d"
target="lean/Patchelf/Elf/PathIndexAssignments.lean"
with tempfile.TemporaryDirectory() as directory:
    env=os.environ|{"GIT_INDEX_FILE":str(Path(directory)/"index")}
    def git(*args,input=None):
        return sp.check_output(["git","-C",repo,*args],env=env,input=input)
    git("read-tree",parent)
    git("apply","--cached","--directory=lean",here/"proofs-only.patch")
    tree=git("write-tree").decode().strip()
    assert tree=="bc5884fbfe70d07cb0e5414d5bf4ce4ac93b4b59"
    assert git("rev-parse",tree+":"+target).strip()==b"d68e1766dd03a51d57d4a9c4ee4f556790cf5df2"
    commit=git("hash-object","-w","-t","commit","--stdin",input=(here/"candidate.commit").read_bytes()).decode().strip()
    assert commit==wanted
    assert git("rev-parse",commit+"^{tree}").decode().strip()==tree
    assert git("rev-parse",commit+"^").decode().strip()==parent
    assert git("diff","--name-only",parent,commit).decode().splitlines()==[target]
    print(commit)
