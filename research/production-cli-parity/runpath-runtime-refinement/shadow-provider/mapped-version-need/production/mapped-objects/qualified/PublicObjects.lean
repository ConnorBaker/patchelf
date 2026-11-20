import ObjectProjection
import SourceChoice
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded MappedRequirements

private theorem object_equality {x y : List ObjectValue} (h : x == y) : x = y := by
  letI : LawfulBEq ByteArray := {
    rfl := fun {x} => by cases x with | mk a => exact beq_self_eq_true a
    eq_of_beq := by
      intro a b h
      cases a with | mk a =>
        cases b with | mk b =>
          exact congrArg ByteArray.mk (eq_of_beq (a := a) (b := b) h) }
  exact eq_of_beq h

theorem objects_of_check (good : checkElected (some role) out pairs = .ok ()) :
    observedObjects out = .ok (some role.objectData) := by
  obtain ⟨after,selected,meaning⟩ := agrees_of_check good
  have same : role.objectData == after.objectData := (Bool.and_eq_true_iff.mp meaning).1
  rw [observed_of_elect selected,object_equality same]

/-- The existing two-key public source certificate identifies the same
    observation of its actual result for every page argument. -/
theorem public_choice_objects (ready : VersionWord.Joint.Sufficient src pairs) (page : Nat) :
    ∃ out, foreignReplaceWithSpelling src pairs page = .ok out ∧
      observedObjects src = observedObjects out := by
  obtain ⟨out,run,checked,_,_⟩ := ready.feasible page
  exact ⟨out,run,(observed_of_elect ready.owner.elected).trans (objects_of_check checked).symm⟩

end Patchelf.Elf.NeededReplacement
#print axioms Patchelf.Elf.NeededReplacement.public_choice_objects
