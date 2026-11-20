import Patchelf.CLI.PathRows
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI StoredNeeded MappedPathSet
namespace OriginalComparison
private theorem nextStep {r : Option α} {f : α → Option β} (hit : r >>= f = some z) :
    ∃ x, r = some x ∧ f x = some z := by
  cases r with
  | none => contradiction
  | some a => exact ⟨a,rfl,hit⟩

private theorem ok_of_option (r : Except String α) (h : r.toOption = some x) : r = .ok x := by
  cases r with
  | error => simp [Except.toOption] at h
  | ok v => exact congrArg Except.ok (Option.some.inj h)

def ComesFrom (src text : ByteArray) (area : Span) (i : Nat) (old : ByteArray) (slot : VersionSlot src) :=
  ∃ z, versionSlotFrom src area i old text = .ok z ∧ z.val = slot

theorem chosenOrigin (src text : ByteArray) (e : ElfFile) (v : ValidElfFile) (row : DynEntry)
    (pool : Elf.Section) (old : ByteArray) (idx : Nat)
    (poolIndex : e.dynstrIdx = some idx) (poolSource : e.sections[idx]? = some pool)
    (before : v.dynstr.toTable.lookup row.value.toNat = some old)
    {bounds : Nat × Nat} {slot : { a : VersionSlot src // ∃ area i old, SlotFrom area i old text a }}
    (selected : exclusiveSlotFrom? src e v row none (some text) = some (bounds,some slot)) :
    ComesFrom src text ⟨pool.offset.val,pool.encodedSize⟩ row.value.toNat old slot.val := by
  unfold exclusiveSlotFrom? at selected
  obtain ⟨pi,ip,h⟩ := nextStep selected
  rw [poolIndex] at ip
  cases ip
  obtain ⟨di,_,h⟩ := nextStep h
  obtain ⟨p,pp,h⟩ := nextStep h
  rw [poolSource] at pp
  cases pp
  obtain ⟨_,_,h⟩ := nextStep h
  obtain ⟨_,_,h⟩ := nextStep h
  obtain ⟨_,_,h⟩ := nextStep h
  obtain ⟨o,op,h⟩ := nextStep h
  rw [before] at op
  cases op
  iterate 12 obtain ⟨_,_,h⟩ := nextStep h
  dsimp only at h
  split at h
  · obtain ⟨_,_,h⟩ := nextStep h
    obtain ⟨cert,found,h⟩ := nextStep h
    have heq := congrArg (Option.map Subtype.val ∘ Prod.snd) (Option.some.inj h)
    change (versionSlotFrom src ⟨pool.offset.val,pool.encodedSize⟩ row.value.toNat old text).toOption = some cert at found
    exact ⟨cert,ok_of_option _ found,Option.some.inj heq⟩
  · change some ((row.value.toNat, row.value.toNat + old.size), none) = some (bounds,some slot) at h
    cases h
end OriginalComparison
