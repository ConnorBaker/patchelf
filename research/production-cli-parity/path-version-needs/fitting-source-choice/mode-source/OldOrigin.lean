import Orig
import Reached
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI StoredNeeded MappedPathSet
namespace OriginalComparison
private theorem step {r : Except String α} {f : α → Except String β}
    (hit : r >>= f = .ok z) : ∃ x, r = .ok x ∧ f x = .ok z := by
  cases r with
  | error => contradiction
  | ok a => exact ⟨a,rfl,hit⟩
def HasSchedule (src : ByteArray) (area : Span) (slot : VersionSlot src) : Prop :=
  ∃ s tables frames, pathNameSource src = .ok (some s) ∧ slot.convert =
    writeVersionMode src s area slot.span slot.bytes tables frames
theorem origin {src old text : ByteArray} {i : Nat} {area : Span} {z : {a : VersionSlot src // SlotFrom area i old text a}}
    (produced : versionSlotFrom src area i old text = .ok z) : HasSchedule src area z.val := by
  unfold versionSlotFrom at produced
  obtain ⟨⟨source,hs⟩,_,p⟩ := step produced
  cases source with
  | none => change Except.error _ = Except.ok _ at p; cases p
  | some s =>
    obtain ⟨_,_,p⟩ := step p
    obtain ⟨_,_,p⟩ := step p
    obtain ⟨_,_,p⟩ := step p
    obtain ⟨_,_,p⟩ := step p
    obtain ⟨_,_,p⟩ := step p
    obtain ⟨_,_,p⟩ := step p
    obtain ⟨tables,_,p⟩ := step p
    obtain ⟨_,_,p⟩ := step p
    obtain ⟨_,_,p⟩ := step p
    extract_lets at p
    split at p
    · cases p
      exact ⟨s,tables,_,hs,rfl⟩
    · change Except.error _ = Except.ok _ at p; cases p
#print axioms origin
end OriginalComparison
