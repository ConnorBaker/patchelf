"""Recheck the retained 1707 client with its archived theorem body and the current admission implication."""
from pathlib import Path
import shutil
import subprocess as sp
import sys


def build(work, repo, env):
    history = repo / "research/compact-editor/raw-provider/nix-fixup/multiple"
    inclusion = history / "inclusion"
    def old(module):
        return sp.check_output(["git", "-C", repo, "show", f"1707d35e2c99a62d6bb8ca019fb0d80d106abc74:editor/proofs/{module}.lean"], text=True)
    def save(module, source):
        (work/(module+".lean")).write_text(source)
    for module in ["Complete", "GeneralNumeric", "Retirement"]:
        save(module, old(module))
    n = old("Named").replace("import Public","import Named",1)
    save("NamedBefore", n[:n.index("theorem both")]+n[n.index("theorem frames"):])
    s = old("Slot").replace("import Named", "import Slot\nimport NamedBefore",1).replace("deriving instance DecidableEq for Area, Entry\n","")
    save("SlotBefore",s.replace("namespace Fit\n","namespace Fit.Before\n",1).replace("end Fit\n","end Fit.Before\n"))
    for f in inclusion.glob("*.lean"):
        text = f.read_text().replace("import Admission\n", "import ArchivedAdmission\n")
        name = "ArchivedAdmission" if f.stem == "Admission" else f.stem
        if name == "NamesBridge":
            text = text.replace("import FittingNames", "import NixInclusion")
            at = "(FitPath.fittingNames src raw i g ns path room free fresh).isSome := by\n"
            assert text.count(at) == 1 and text.count("simp only [FitPath.fittingNames") == 1
            text = text.replace(at, at + "  apply Comparison.fitting_includes src raw i g ns path room free fresh\n")
            text = text.replace("simp only [FitPath.fittingNames,", "simp only [PriorNix.fittingNames,")
        save(name,text)
    body = old("NixFixup").split("  let construct (rev",1)[1].split("\nend NixFixup",1)[0]
    assert ("  let construct (rev"+body).replace("← Fit.qualifiedAction rev src target","← setter rev src target") in (work/"NixAdmission.lean").read_text()
    sp.run([sys.executable, "-B", history / "independent-retirement/bind.py", work/"LiteralNix.lean"], check=True)
    sp.run([sys.executable, "-B", inclusion / "enrich.py", work], check=True)
    for m in "Complete GeneralNumeric Retirement SourceSelect NamedBefore NamesBridge SlotBefore FinishBridge FittingBridge Accept Enriched ArchivedAdmission NixAdmission LiteralNix PublicPrior".split():
        sp.run(["lean","-DwarningAsError=true","-DmaxHeartbeats=2200000","-o",m+".olean",m+".lean"],cwd=work,env=env,check=True)
