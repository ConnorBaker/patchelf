"""Generate independent copies of the three previous functions from their Git sources."""
from pathlib import Path
import subprocess
import sys

base34 = "1e5a805178b10ec247cbb83314cfd3d87f140196"
base35 = "32e0f83fbb1f5ac9df6980460490c8deed43cbdc"
here = Path(__file__).resolve().parent

declarations = (
    ("PathConstruction", "FitPath", "private def finish (", "\ndef certify", "finish", "src req s g", "open private finish from PathConstruction"),
    ("WheelStage", "Wheel", "def ticket (", "\ndef second", "ticket", "src old new", ""),
    ("RemoveSource", "PathRemoval", "def construct (", "\nend PathRemoval", "construct", "src", "open private tags from RemoveSource"),
)


def prepare(work, repo, revision):
    def original(module):
        return subprocess.check_output(
            ["git", "show", f"{revision}:editor/proofs/{module}.lean"], cwd=repo, text=True)

    for module, namespace, start, stop, name, arguments, imports in declarations:
        source = original(module)
        header = source[:source.index("namespace " + namespace)]
        header = header.replace("open private refsIn graph from Roster", "open private refsIn from Roster")
        begin = source.index(start)
        body = source[begin:source.index(stop, begin)].replace("def " + name + " (", "def previous (", 1)
        theorem = f"""
theorem same{name} : @previous = @{name} := by
  funext {arguments}
  unfold previous {name}
  simp only [Fit.referencesAt,bind_assoc,pure_bind]
  all_goals rfl
end {namespace}
"""
        (work / f"{module}Agreement.lean").write_text(
            f"import Audit\n{header}{imports}\nset_option maxHeartbeats 2500000\nnamespace {namespace}\n{body}\n{theorem}")

    agreement = (here / "Agreement.lean").read_text()
    resources = (here / "Resources.lean").read_text()
    if revision == base35:
        agreement = agreement.replace("  namesAt readings from Editor.Dynamic",
                                      "  readings from Editor.Dynamic\nopen private refsIn from Roster")
        agreement = agreement.replace("namesAt pool ops", "refsIn pool ops")
        agreement = agreement.replace("by simp only [Image.references,elected,storage,bind,Except.bind,found]",
            "by change (do refsIn (Image.pool v) (← Image.operands v b)) = _; simpa only [elected,storage,bind,Except.bind] using found")
        resources = resources.replace("namesAt readings", "readings").replace("refsIn,namesAt,", "refsIn,")
        resident = original("Resident")
        start, end = "private theorem fixedFold", "end Resident"
        resources = resources[:resources.index(start)] + resident[resident.index(start):resident.index(end)] + resources[resources.index(end):]
    (work / "Agreement.lean").write_text(agreement)
    (work / "Resources.lean").write_text(resources)


if __name__ == "__main__":
    prepare(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
