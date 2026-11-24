"""Prove that the ordinary Header.check accepts the same inputs before and after the patch."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[2]
editor = Path(sys.argv[1]).resolve()
prior = subprocess.check_output(["git","-C",repo,"show","1f43e6e48:editor/Editor/Header.lean"],text=True)
block = prior[prior.index("private def identified"):prior.index("def osAbi")]
old = block.replace("identified","priorId").replace("def check ","def priorCheck ")
current = (editor/"Editor/Header.lean").read_text()
audit = current.replace("def osAbi",old+(here/"domain.lean.inc").read_text()+"\ndef osAbi",1)
with tempfile.TemporaryDirectory(prefix="check-header-domain-") as tmp:
    p = Path(tmp)
    (p/"HeaderAudit.lean").write_text(audit)
    subprocess.run(["lean","-o","HeaderAudit.olean","HeaderAudit.lean"],cwd=p,check=True)
    subprocess.run(["leanchecker","HeaderAudit"],cwd=p,env=dict(os.environ,LEAN_PATH=tmp),check=True)
