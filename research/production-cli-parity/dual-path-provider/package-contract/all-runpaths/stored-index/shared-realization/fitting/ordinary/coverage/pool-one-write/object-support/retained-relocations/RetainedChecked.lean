import FromOriginalObjects
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource I386Image

/-- Comparator at the same postcondition. It executes the complete candidate to qualify. -/
def retainedChecked (src raw : ByteArray) (force : Bool) : Except String {q : Project src raw force //
    Single.moveRawPool src q.s raw force = .ok (image q.p src) ∧ retainChanged src (image q.p src) = .ok ()} := do
  let ⟨q,made,remaining,_⟩ ← allInitialObjects src raw force
  let ⟨u,relocations⟩ ← getRead (retainRuntimeRelocations src (image q.p src))
  return ⟨q,made,by cases u; rw [remaining,relocations]; split <;> rfl⟩
