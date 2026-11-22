"""Refactor the selected staged mover's sole position expression and check zero displacement."""
from pathlib import Path
import subprocess
import sys

repo, destination = sys.argv[1:]
code = subprocess.check_output(
    ["git", "-C", repo, "show", "74a206848:lean/Patchelf/Elf/MappedPathSet.lean"],
    text=True,
)
body = code[code.index("def moveRawPool ("):code.index("def retainsCounted (")].rstrip()
for old, new in [
    ("def moveRawPool (src", "def atDemand (reserve : Nat) (src"),
    ("Layout.roundUp oldEnd alignment", "Layout.roundUp (oldEnd+reserve) alignment"),
]:
    assert body.count(old) == 1
    body = body.replace(old, new)
Path(destination).write_text(
    "import Patchelf.Elf.MappedPathSet\n"
    "namespace Patchelf.Elf.ClassView.MappedPathSet\nopen StoredNeeded\n" + body +
    "\n\ntheorem atDemand_zero (src raw : ByteArray) (s : PathNameSource) (force : Bool) :\n"
    "    atDemand 0 src s raw force = moveRawPool src s raw force := rfl\n"
    "#print axioms atDemand_zero\nend Patchelf.Elf.ClassView.MappedPathSet\n"
)
