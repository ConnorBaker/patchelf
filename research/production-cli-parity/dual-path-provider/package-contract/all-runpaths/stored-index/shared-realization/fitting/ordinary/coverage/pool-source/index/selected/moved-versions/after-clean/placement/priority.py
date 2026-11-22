"""Audit the exact first arm against the selected declarations by definitional equality."""
from pathlib import Path
import subprocess
import sys

repo, out = sys.argv[1:]
def body(module, start, finish):
    s = subprocess.check_output(["git","-C",repo,"show","74a206848:lean/Patchelf/"+module+".lean"],text=True)
    return s[s.index("def "+start+" ("):s.index("\ndef "+finish+" (",s.index("def "+start+" ("))]
sections = ["""import Patchelf.CLI.Flags
namespace Patchelf.Elf.ClassView.PathVersionNeeds
""",body("Elf/PathVersionNeeds","roleImports","importsAt").replace("def roleImports (","def previousRoleImports ("),
"""
theorem preservesRoleImports (src : ByteArray) (v : View) (r : PathNameRole)
    (req : List Demand) (clear : Clear) :
    roleImports src v r req clear = previousRoleImports src v r req clear := rfl
#print axioms preservesRoleImports
end Patchelf.Elf.ClassView.PathVersionNeeds
namespace Patchelf.Elf.ClassView.MappedPathSet
open StoredNeeded
""",body("Elf/MappedPathSet","moveRawPool","retainsCounted").replace("def moveRawPool (","def previousMoveRawPool ("),
"""
theorem preservesFirstMove (src : ByteArray) (s : PathNameSource) (raw : ByteArray) (force : Bool) :
    moveRawPool src s raw force = previousMoveRawPool src s raw force := rfl
#print axioms preservesFirstMove
end Patchelf.Elf.ClassView.MappedPathSet
namespace Patchelf.CLI
open Patchelf.Elf
""",body("CLI/Flags","moveOrdinaryPool","flagFile").replace("def moveOrdinaryPool (","def previousMoveOrdinaryPool (").replace("MappedPathSet.moveRawPool","MappedPathSet.previousMoveRawPool"),
"""
theorem preservesPriorSuccess (input raw out : ByteArray) (e : ElfFile)
    (h : previousMoveOrdinaryPool input e raw = .ok out) :
    (moveOrdinaryPool input e raw <|> moveOrdinaryPool input e raw true) = .ok out := by
  change (previousMoveOrdinaryPool input e raw <|> _) = _
  rw [h]
  rfl
#print axioms preservesPriorSuccess
end Patchelf.CLI
"""]
Path(out).write_text("".join(sections))
