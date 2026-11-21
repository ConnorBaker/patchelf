import AddRetained
import Patchelf.Elf.SourceInsertion.WindowCache
open Patchelf Elf CLI ClassView I386Image OrderedAdd OrderedAddRetention

/-- Availability for a caller with a fixed physical policy. -/
def single (src name : ByteArray) (page : Nat) (compact : Bool) :
    Except String {out : ByteArray // checkedAddLayout src name page compact=.ok out ∧
      Nonempty (Witness src name out) ∧ Nonempty (Retained src out) ∧
      ∃ rs, (StoredNeeded.noRuntimeCache out.size).run out=.ok ((),rs)} := do
  let ⟨p,accepted⟩ ← getRead (prepareLayout src name page compact)
  let e ← retained src name p.image p.frame p.world p.rows p.active
  let ⟨cache⟩ ← p.image.cacheReads src p.frame
  return ⟨p.image.out,candidate p accepted e,p.effect,⟨e⟩,cache⟩
