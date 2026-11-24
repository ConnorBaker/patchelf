"""Check the extended stopped-row reading and old-success inclusion against frozen source."""
from pathlib import Path
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
root=here.parents[7]
candidate=Path(sys.argv[1]).resolve()
reference="2d92394358b74d9a283dea726c49413d6d17e7d1"
src=subprocess.check_output(["git","-C",root,"show",reference+":editor/Editor/Dynamic.lean"],text=True)
edited=candidate/"Editor/Dynamic.lean"
digest=hashlib.sha256(edited.read_bytes()).hexdigest()
joined=digest=="e166d79e9961d7b776537561d810c540760da99395a210eac84eeb69709297d7"
assert joined or digest=="1d9d2b9ce5e1fd24af259e0fa21ff4098fca2b3ff58422d31f673adbe5d2787c",edited
move=src[src.index("private def moveTable "):src.index("/-- Prepend in the common")]
move=move.replace("private def moveTable ","private def previousMove ")
# These fields are private in Editor.Dynamic. An external comparison needs
# their names qualified to refer to the same definitions.
move=move.replace("v.placementReads src","Image.placementReads v src").replace("v.has 21","Image.has v 21")
for fld in ("dynamic","ps","ss","metadata"):
    move=move.replace("v."+fld,"(Image."+fld+" v)")
flags=src[src.index("def updateFlags "):src.index("theorem noDefaultLib_reads")]
flags=flags.replace("def updateFlags ","private def previousUpdate ").replace("def noDefaultLib ","def previousFlags ").replace("(updateFlags existing)","(previousUpdate existing)")
template=(here/"Comparison.lean.in").read_text()
if joined:
    # Successful old flag edits never enter moveTable; the joined allocator also
    # admits an independent larger domain for callers that do move a table.
    template=template[:template.index("theorem originalMove")]+template[template.index("private theorem previousFlagsWrite"):]
proof=template.replace("-- PREVIOUS WRITER",("" if joined else move)+flags)
with tempfile.TemporaryDirectory() as directory:
    work=Path(directory)
    shutil.copyfile(here/"Prefix.lean",work/"Prefix.lean")
    (work/"Compare.lean").write_text(proof)
    (work/"FirstFlagsAudit.lean").write_text("import Compare\n"
        "#print axioms Editor.Dynamic.prefixedRead\n#print axioms Editor.Dynamic.previouslySuccessful\n"
        + ("" if joined else "#print axioms Editor.Dynamic.originalMove\n"))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[
        work,candidate/".lake/build/lib/lean",candidate/"proofs/.lake/packages/batteries/.lake/build/lib/lean"])))
    for m in ("Prefix","Compare","FirstFlagsAudit"):
        subprocess.run(["lean","-DwarningAsError=true","-o",m+".olean",m+".lean"],cwd=work,env=env,check=True)
    subprocess.run(["leanchecker","--fresh","FirstFlagsAudit"],cwd=work,env=env,check=True)
