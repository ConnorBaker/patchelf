"""Elaborate the old-to-new relation against the exact selected and proposed writers."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
baseline = Path(sys.argv[1]).resolve()
new = Path(sys.argv[2]).resolve()
relative = Path("Editor/ResolutionNote.lean")
for file, digest in ((baseline / relative, "987cc28a80b4ee016800a2308631b754e78c2e5ae5d61f40c5559c25363e4478"), (new / relative, "cb336a93d7bc2eddff5c6ec6e6f3653d2b3d9e1c41b16da374df9a58181ff3ae")):
    assert hashlib.sha256(file.read_bytes()).hexdigest() == digest, file
candidate = (new / relative).read_text()
insertion = candidate[candidate.index("private def insert "):candidate.index("def stale")]
insertion = insertion.replace("private def insert ", "private def compatibleInsert ")
publication = candidate[candidate.index("private def checked"):candidate.index("theorem publish_reads")]
publication = publication.replace("private def checked", "private def compatibleChecked")
publication = publication.replace("out ← insert ", "out ← compatibleInsert ")
publication = publication.replace("def publish ", "def compatiblePublish ").replace("<$> checked ", "<$> compatibleChecked ")
comparison = (here / "Inclusion.lean.in").read_text().replace("-- INSERT IMPLEMENTATION",insertion).replace("-- PUBLISH IMPLEMENTATION",publication)
with tempfile.TemporaryDirectory() as directory:
    work=Path(directory)
    (work/"Inclusion.lean").write_text(comparison)
    for m in ("First","NoCarrier"):
        shutil.copyfile(here / (m+".lean"),work / (m+".lean"))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p) for p in (
        work, baseline/"proofs/.lake/build/lib/lean",baseline/".lake/build/lib/lean",
        baseline/"proofs/.lake/packages/batteries/.lake/build/lib/lean")))
    mods=["First","NoCarrier","Inclusion"]
    exports=["CommandLaw.firstBuild","ResolutionNote.noCarrier","Editor.ResolutionNote.preservesPublication"]
    def run(*cmd):
        subprocess.run(cmd,cwd=work,env=env,check=True)
    for m in mods:
        run("lean","-DwarningAsError=true","-o",m+".olean",m+".lean")
    (work/"CarrierAudit.lean").write_text("".join("import "+m+"\n" for m in mods)+
        "\n".join("#print axioms "+n for n in exports)+"\n")
    run("lean","-DwarningAsError=true","-o","CarrierAudit.olean","CarrierAudit.lean")
    run("leanchecker","--fresh","CarrierAudit")
