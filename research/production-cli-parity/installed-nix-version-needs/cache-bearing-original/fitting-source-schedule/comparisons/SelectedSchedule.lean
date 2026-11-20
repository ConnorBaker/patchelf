import OriginalSchedule
import ComparedSelection
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI StoredNeeded MappedPathSet
namespace SlotComparison
theorem selected_schedule (src text : ByteArray) (e : ElfFile) (v : ValidElfFile) (row : DynEntry)
    (pool : Elf.Section) (was : ByteArray) (idx : Nat)
    (poolIndex : e.dynstrIdx = some idx) (poolSource : e.sections[idx]? = some pool)
    (before : v.dynstr.toTable.lookup row.value.toNat = some was)
    {slot : VersionSlot src} {bounds : Nat × Nat}
    (selected : exclusiveSlotAt? src e v row none (some text) = some (bounds,some slot)) :
    slot.schedule tag = oldPlan src ⟨pool.offset.val,pool.encodedSize⟩ slot tag := by
  unfold exclusiveSlotAt? at selected
  cases h : exclusiveSlotFrom? src e v row none (some text) with
  | none => simp [h] at selected
  | some pair =>
    obtain ⟨bounds',cert⟩ := pair
    cases cert with
    | none => simp [h] at selected
    | some cert =>
      simp [h] at selected
      obtain ⟨z,ok,ident⟩ := chosenOrigin src text e v row pool was idx poolIndex poolSource before h
      rw [← selected.2, ← ident]
      exact produced_schedule ok
#print axioms selected_schedule
end SlotComparison
