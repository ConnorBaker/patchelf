"""Materialize old pure definitions from the release under distinct names for same-environment kernel checks."""
from pathlib import Path
import subprocess

BASE = "30327376fe9e0b6a1747dc46091a00b7f33ec884"

def modules(repo, work):
    def source(name):
        return subprocess.check_output(["git","-C",repo,"show",BASE+":editor/proofs/"+name+".lean"],text=True)
    named=source("Named").replace("namespace Fit.Named","namespace LegacyNamed").replace("end Fit.Named","end LegacyNamed")
    directory=source("WheelDirectory")
    wrapper=directory[directory.index("def projectedTable"):directory.index("private def View.tables")]
    named=named.replace("namespace LegacyNamed\n","namespace LegacyNamed\n"+wrapper)
    (work/"LegacyNamed.lean").write_text(named)
    s=source("SonameFile")
    first=s[s.index("def namedAfter"):s.index("private def args")]
    last=s[s.index("def sonameFile"):s.index("end OrderedNames")]
    before=("import Previous\nimport SonameFile\n"+s[s.index("open Editor"):s.index("namespace OrderedNames")]
        +"open private linkedName from SonameFile\nnamespace OrderedNames\n"
        +first.replace("def namedAfter","def archivedAfter").replace("Fit.Named.project","LegacyNamed.project")
        +last.replace("def sonameFile","def archivedFile").replace("← namedAfter","← archivedAfter"))
    (work/"Before.lean").write_text(before+"end OrderedNames\n")
    remove=source("RemoveSource")
    begin=remove[:remove.index("namespace PathRemoval")].replace("import FittingNames","import Admission\nimport RemoveSource")
    kept=remove[remove.index("def retained"):remove.index("def construct")].replace("def retained","def archivedRetained")
    kept=kept.replace("Fit.Named.project src ws","(LegacyNamed.project src ws).map Fit.Named.migrated")
    (work/"BeforeRemove.lean").write_text(begin+"open private tags from RemoveSource\nnamespace PathRemoval\n"+kept+"end PathRemoval\n")
    prov=source("Provider")
    body=prov[prov.index("private def removal"):].replace("private def removal","def archivedRemoval")
    body=body.replace("PathRemoval.retained","PathRemoval.archivedRetained").replace("← namedAfter","← archivedAfter").replace("← removal","← archivedRemoval")
    body=body.replace("def construct","def archivedProvider").replace("← OrderedNames.sonameFile","← OrderedNames.archivedFile")
    (work/"BeforeProvider.lean").write_text('import BeforeRemove\nimport Provider\n'+prov[prov.index("open Editor"):prov.index("namespace WheelProvider")]
        +"open private paths from Provider\nnamespace WheelProvider\n"+body)
