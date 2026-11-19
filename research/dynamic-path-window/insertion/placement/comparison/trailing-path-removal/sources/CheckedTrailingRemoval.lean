import TrailingPathRemoval
import CheckedGapInsertion
namespace ElfDenotation.TrailingPathRemoval
open Growth DirectBoundary
/-- Standalone last-path policy; same actual Boundary and checked None Effect.
This is not the first-path or shrinking removal entrypoint. -/
def realize (source : Buffer) : Except String
    {target : Buffer // ∃ (before : Boundary source) (after : Boundary target) (watch : InsertionContext.Watch),
      readBoundary source = .ok before ∧ InsertionContext.watch source before = .ok watch ∧
      readBoundary target = .ok after ∧ CheckedGapInsertion.Effect before after none watch} := do
  let before ← MonadAttach.attach (readBoundary source)
  let watch ← MonadAttach.attach (InsertionContext.watch source before.val)
  let target ← construct source before.val
  let after ← MonadAttach.attach (readBoundary target)
  let checked ← CheckedGapInsertion.certify before.val after.val none watch.val
  return ⟨target,before.val,after.val,watch.val,before.property,watch.property,after.property,checked.down⟩
end ElfDenotation.TrailingPathRemoval
