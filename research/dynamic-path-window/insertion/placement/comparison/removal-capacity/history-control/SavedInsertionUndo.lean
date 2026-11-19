import CheckedGapInsertion
namespace ElfDenotation.CheckedGapInsertion
open Growth LocalRoles RoleCore
/-- Algebraic undo of a certified insertion, distinct from standalone path deletion. -/
theorem Effect.undo_insertion (forward : Effect before mid (some (mode,path)) watch)
    (absent : ((entries before.image).all fun e => !(e.tag == 15 || e.tag == 29)) = true) :
    Effect mid before none watch := by
  obtain ⟨old,new,readOld,readNew,same⟩ := forward
  refine ⟨new,old,readNew,readOld,?_⟩
  rw [same]
  change old.val = {old.val with ordered := (DirectSpecification.pathMeaning none (DirectSpecification.pathMeaning (some (mode,path)) old.val.ordered))}
  rw [InsertionInverse.remove_insert mode path old.val.ordered (by simpa only [old.property.1] using absent)]

/-- Returning the stored original realizes undo without reinterpreting or reconstructing it. -/
def savedUndo (source : Buffer) (before : DirectBoundary.Boundary source)
    (readback : DirectBoundary.readBoundary source = .ok before)
    (mid : DirectBoundary.Boundary middle) (forward : Effect before mid (some (mode,path)) watch)
    (absent : ((entries before.image).all fun e => !(e.tag == 15 || e.tag == 29)) = true) :
    {out : Buffer // ∃ after : DirectBoundary.Boundary out,
      DirectBoundary.readBoundary out = .ok after ∧ Effect mid after none watch} :=
  ⟨source,before,readback,forward.undo_insertion absent⟩
end ElfDenotation.CheckedGapInsertion
