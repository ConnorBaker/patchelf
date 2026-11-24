"""Abstract the single shared call in each of the two historical public clients."""
from pathlib import Path
import subprocess


def build(folder, repo, revision):
    def source(module):
        return subprocess.check_output(["git", "-C", repo, "show", f"{revision}:editor/proofs/{module}.lean"], text=True)
    slot = source("Slot")
    body = slot.split("private def fittingAction ", 1)[1].split("end Fit", 1)[0]
    assert body.count("← FitPath.fitting ") == 1
    body = body.replace("← FitPath.fitting ", "← fit ").replace("def qualifiedAction ", "def setter (fit : type_of% @FitPath.fitting) ")
    body = body.replace("match fittingAction reversed", "match action fit reversed")
    body = body.replace("def qualify ", "def file (fit : type_of% @FitPath.fitting) ").replace("(qualifiedAction false", "(setter fit false")
    head = slot.split("namespace Fit", 1)[0].replace("import PathConstruction", "import WholeFit\nimport Slot")
    nix = source("NixFixup").split("def fromOriginal ", 1)[1].split("end NixFixup", 1)[0]
    assert nix.count("← Fit.qualifiedAction ") == 1
    nix = nix.replace("← Fit.qualifiedAction ", "← setter ")
    out = head + "namespace Comparison.SlotCall\nopen Fit\ndef action (fit : type_of% @FitPath.fitting) " + body
    out += "\nend Comparison.SlotCall\nnamespace Comparison.OldNix\nopen NixFixup\ndef withSetter (setter : type_of% @Fit.qualifiedAction) " + nix + "\nend Comparison.OldNix\n"
    (Path(folder) / "RetainedSource.lean").write_text(out)
