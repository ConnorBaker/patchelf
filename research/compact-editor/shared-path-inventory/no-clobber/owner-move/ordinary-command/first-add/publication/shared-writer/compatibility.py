"""Compile the original source constructors alongside the proposed proof package."""
from pathlib import Path
import subprocess
import sys
import tempfile


def section(text, start, end):
    begin = text.index(start)
    return text[begin:text.index(end, begin)]


def compare(original):
    def source(name):
        return (original / (name + ".lean")).read_text()

    slot = source("Slot")
    original_type = section(slot, "def OrderedPublished", "abbrev Published")
    rows = [
        "import Audit", "open Editor Header Dynamic CommandLaw FileReading",
        "open private image Image.dynamicObjects from Editor.Dynamic",
        "namespace Fit", original_type.replace("def OrderedPublished", "private def previousPublished"),
        "theorem samePublished : @OrderedPublished = @previousPublished := rfl", "end Fit",
    ]
    original_type = section(source("SourceFile"), "def ResultAt", "def Result (")
    rows += ["namespace Resident", original_type.replace("def ResultAt", "private def previousResult"),
             "theorem sameResult : @ResultAt = @previousResult := rfl", "end Resident"]

    for name, ns, constructor, end in [
        ("SourceFile", "Resident", "certifiedWrites", "def sourceFile"),
        ("WheelFile", "Wheel", "construct", "end Wheel"),
        ("NixFixup", "NixFixup", "fromOriginal", "end NixFixup"),
    ]:
        decl = "def " + constructor
        old = section(source(name), decl, end).replace(decl, "private def previousConstructor", 1)
        rows += ["namespace " + ns, old,
                 f"theorem sameConstructor : @{constructor} = @previousConstructor := rfl", "end " + ns]

    first = section(source("FirstPath"), "theorem firstEmptyFile", " := by")
    rows += ["open private emptyArgs from FirstPath", first.replace("theorem firstEmptyFile", "theorem previousEmpty") +
             " := firstEmptyFile file keep add plain head names legacy modern cache shown quiet read"]
    headers = section(slot, "open Editor", "namespace Fit")
    rows += [headers.replace("deriving instance DecidableEq for Area, Entry", ""),
             "namespace EarlierFit", "open Fit", section(slot, "private def need", "end Fit\n"),
             "end EarlierFit", "theorem previousFitting : @Fit.qualify = @EarlierFit.qualify := rfl",
             "#print axioms CommandLaw.writeResult_of"]
    return "\n\n".join(rows) + "\n"


if __name__ == "__main__":
    original, proposed = map(lambda p: Path(p).resolve(), sys.argv[1:])
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "Compatibility.lean"
        file.write_text(compare(original))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DmaxHeartbeats=1500000",
                        "-R", tmp, "-o", file.with_suffix(".olean"), file], cwd=proposed, check=True)
        subprocess.run(["lake", "env", "env", "sh", "-c",
                        'export LEAN_PATH="$1:$LEAN_PATH"; exec leanchecker --fresh Compatibility',
                        "compatibility", tmp], cwd=proposed, check=True)
