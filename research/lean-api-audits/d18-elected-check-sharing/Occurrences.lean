import Compare
import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView
namespace CheckerSharing.OccurrenceReference
open Patchelf.CLI.PathOccurrences
def check (src : ByteArray) (s : PathNameSource) (raw : ByteArray) (force : Bool)
    (out : ByteArray) : Except String ByteArray := do
  let some target ← pathNameSource out | throw "missing emitted path roles"
  if !multiple s then
    let _ ← MappedPathSet.checkElected src s target (InterpSection.visible raw) force out (raw.data.contains 0)
    checkCounted src s target raw force
  else
    checkCounted src s target raw force
    need (MappedPathSet.normalize target.meaning == (← goal src s raw force)) "published search-path occurrences differ"
    need (MappedPathSet.policies target == MappedPathSet.policies s) "retained dynamic policy changed"
    MappedPathSet.retainChanged src out
    PathVersionNeeds.check src s out target
  return out

end CheckerSharing.OccurrenceReference
namespace CheckerSharing
attribute [local irreducible] Patchelf.Elf.ClassView.pathNameSource
  Patchelf.Elf.ClassView.MappedPathSet.checkRead Patchelf.Elf.ClassView.MappedPathSet.checkElected
theorem occurrences_eq (src : ByteArray) (s : PathNameSource) (raw : ByteArray)
    (force : Bool) (out : ByteArray) :
    Patchelf.CLI.PathOccurrences.check src s raw force out = OccurrenceReference.check src s raw force out := by
  unfold Patchelf.CLI.PathOccurrences.check OccurrenceReference.check
  cases h : pathNameSource out with
  | error e => rfl
  | ok optional =>
    cases optional with
    | none => rfl
    | some target =>
      simp only [Bind.bind,Except.bind]
      rw [read_eq src s target _ force out h,retained_eq src out target h]
end CheckerSharing
#print axioms CheckerSharing.raw_eq
#print axioms CheckerSharing.check_eq
#print axioms CheckerSharing.occurrences_eq
