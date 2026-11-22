import PublicCut
open Patchelf Elf CLI
namespace StructuralSet
/-- The changed branch has the old success and failure continuations at all result types. -/
theorem branch {β : Type} (raw dest file keep cfg enrolled path src a c refuse)
    (next : IO Unit → β) (bad : String → β) :
    (match h : pathOrNeededBytes a cfg src c with
    | .ok r => next (approved raw dest file keep cfg enrolled path src a c r h refuse)
    | .error why => bad why) =
    (match pathOrNeededBytes a cfg src c with
    | .ok r => next (commitPrepared a cfg path src r refuse)
    | .error why => bad why) := by
  rw [approved_eq]
  dsimp only
  cases h : pathOrNeededBytes a cfg src c <;> rfl
end StructuralSet
