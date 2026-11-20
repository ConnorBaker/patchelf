import Patchelf.Elf.StackPlacement

namespace Patchelf.Elf.ClassView

theorem acceptsStartupOffset_iff (reads : List (Nat × UInt8)) (offset : Nat) :
    acceptsStartupOffset reads offset = true ↔
    ∀ key ∈ reads, (offset >>> (8 * key.1)).toUInt8 = key.2 := by
  simp [acceptsStartupOffset]

theorem offset_read_agreement (reads : List (Nat × UInt8)) (first second : Nat)
    (h₁ : acceptsStartupOffset reads first) (h₂ : acceptsStartupOffset reads second)
    {i : Nat} {value : UInt8} (elected : (i, value) ∈ reads) :
    (first >>> (8*i)).toUInt8 = (second >>> (8*i)).toUInt8 :=
  ((acceptsStartupOffset_iff ..).mp h₁ _ elected).trans
    ((acceptsStartupOffset_iff ..).mp h₂ _ elected).symm

end Patchelf.Elf.ClassView

#print axioms Patchelf.Elf.ClassView.acceptsStartupOffset_iff
#print axioms Patchelf.Elf.ClassView.offset_read_agreement
