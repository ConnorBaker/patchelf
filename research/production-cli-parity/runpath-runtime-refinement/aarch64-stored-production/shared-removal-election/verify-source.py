"""Check all historical comparands verbatim against the pinned git tree."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).parent
old = "5a9d5f6e8eea925ddaced6549e7dd75f4f1e4821"
before = "import Patchelf.Elf.StoredRunpathStop\nnamespace Patchelf.Elf.ClassView.StoredRunpath.Before\nopen StoredNeeded\n"
for module, names in [
    ("StoredRunpathRemoval", ["removalPlan", "remove"]),
    ("StoredRunpathStop", ["checkStop", "stopPlan", "removeStop", "removePreferred"]),
]:
    text = subprocess.check_output(["git","-C",sys.argv[1],"show",f"{old}:lean/Patchelf/Elf/{module}.lean"], text=True)
    for name in names:
        start = text.index("def " + name + " ")
        before += "\n" + text[start:text.index("\n\n",start)] + "\n"
assert (here/"Before.lean").read_text() == before+"\nend Patchelf.Elf.ClassView.StoredRunpath.Before\n"
