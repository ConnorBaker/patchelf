import OccurrenceSource
import PrioritySelection
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.NeededReplacement Patchelf.Elf.ClassView.NeededRoleRows
namespace VersionWord.Joint

structure Sufficient (src : ByteArray) (pairs : List Names) where
  original : Observation
  seen : interpret src = .ok original
  owner : Owner src
  fitted : Fitted src pairs owner.source original
  spans : List Span
  cache : (noRuntimeCache src.size).run src = .ok ((),spans)
  feasible : ∀ page, ∃ out, foreignReplaceWithSpelling src pairs page = .ok out ∧
    (MappedRequirements.checkElected (some owner.source) out pairs = .ok () ∧
     interpret out = .ok (original.1.map (action pairs),original.2) ∧ retainForeignOperands src out = .ok ())

def sufficient (src : ByteArray) (pairs : List Names) : Except String (Sufficient src pairs) := do
  let o ← owner src
  let ⟨obs,h⟩ ← record (interpret src)
  let r ← realize src pairs o obs h
  let ⟨((),ss),cache⟩ ← record ((noRuntimeCache src.size).run src)
  match n : effectivePairs pairs o.source.dependencies with
  | _::_::_ => return ⟨obs,h,o,r,ss,cache,choose_joint o.elected cache h n r.run⟩
  | _ => throw "expected two effective original dependency names"
end VersionWord.Joint
#print axioms VersionWord.Joint.sufficient
