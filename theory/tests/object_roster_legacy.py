"""Check the object-only projection against the former ELF64-LE acquisition on every input."""
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[2]
source = "theory/ElfTheory/PoolUses.lean"
old = subprocess.check_output(["git", "show", "d69c368006c6b04b67c1c8eaab9e889b91cc0a63"], cwd=root, text=True)
new = (root / source).read_text()
# The old and new definitions share these identical private readers.


def cut(s, start, stop):
    begin = s.index(start)
    return s[begin:s.index(stop, begin + len(start))]


for start, stop in [("/-- Acquire precisely", "/-- Extra dynamic"), ("private def symbolNames", "/--")]:
    assert cut(old, start, stop) == cut(new, start, stop)
predecessor = cut(old, "private def symbolDomain", "private def symbolNames") + cut(old, "def objectsFor", "/-- Compose a visible")
proof = new + '''
open ElfTheory Editor.Header Acquisition
open ElfTheory.NeededRead (mapped)
namespace ElfTheory.PreviousPool
open ElfTheory.PoolUses (unique symbolNames)
''' + predecessor.replace("private def", "def") + '''end ElfTheory.PreviousPool
open ElfTheory.PoolUses (symbolObjects symbolDomain)
private abbrev le64 : Format := ⟨true,false⟩
theorem legacyObjectProjection (targets : List Area) (size : Nat) (ps ss : Array Entry) (entries : List (Nat × Nat)) :
    PoolUses.objectsWith false targets size ps ss le64 entries = PreviousPool.objectsFor targets size ps ss le64 entries := by
  unfold PoolUses.objectsWith PreviousPool.objectsFor
  simp only [show symbolDomain le64 = PreviousPool.symbolDomain le64 from rfl,
             show symbolObjects false le64 = PreviousPool.symbolObjects le64 from rfl]
  rcases h6 : NeededRead.values entries 6 with _ | ⟨va,_ | ⟨v,vs⟩⟩ <;>
    rcases h11 : NeededRead.values entries 11 with _ | ⟨n,_ | ⟨k,ks⟩⟩ <;> try rfl
  all_goals
    iterate 25 (cases n <;> first | rfl | rename_i n)
    try rfl
#print axioms legacyObjectProjection'''
subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root / "theory", input=proof, text=True, check=True)
