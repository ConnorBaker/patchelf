"""Print a Lean module proving the candidate's entire observe function agrees with the old one."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess

args = ArgumentParser(description=__doc__)
args.add_argument("candidate", type=Path, help="candidate Editor/SymbolHash.lean")
opt = args.parse_args()
old = subprocess.check_output(
    ["git", "show", "c9fd3eb18:editor/Editor/SymbolHash.lean"], text=True
)
end = "end Editor.SymbolHash"
kernels = old[old.index("private def heads?"):old.index("/-- Rebucket")]
kernels = kernels.replace("heads?", "oldHeads?").replace("gnuTable", "oldGnuTable")
observe = old[old.index("def observe "):old.index(end)]
observe = observe.replace("def observe ", "def oldObserve ").replace("gnuTable", "oldGnuTable")
law = """theorem observe_eq_old (f isGNU table names) :
    observe f isGNU table names = oldObserve f isGNU table names := rfl
"""
print(opt.candidate.read_text().replace(end, kernels + observe + law + end), end="")
