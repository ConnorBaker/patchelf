import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf ClassView

namespace GrantedPool
def fileSizeAt (p : Slot → Nat) (n : Nat) (slot : Slot) : Nat :=
  match slot with | .fileSize => n | k => p k

private theorem outside (l r k a : Nat) (grown : l≤r) (keep : a<l ∨ r≤a) :
    (Span.mk l (k-l)).overlaps ⟨a,1⟩ = (Span.mk r (k-r)).overlaps ⟨a,1⟩ := by
  apply Bool.eq_iff_iff.mpr
  simp [Span.overlaps]
  omega

/-- Equality of loader byte origins for a grant outside an enrolled address.
Either activation is allowed. The statement compares actual loadPages/activePages.
A separate equality on the resulting physical byte is needed for its value. -/
theorem pageOrigin (opened : Bool) (page : Nat) (p : Slot → Nat) (n a : Nat)
    (positive : p .fileSize ≠ 0) (grown : p .fileSize ≤ n) (bss : n < p .memorySize)
    (pg : page ≠ 0)
    (samePage : Layout.roundUp (p .address+p .fileSize) page = Layout.roundUp (p .address+n) page)
    (keep : a < p .address+p .fileSize ∨ p .address+n ≤ a) :
    initialByte [activePages opened page p] a = initialByte [activePages opened page (fileSizeAt p n)] a := by
  have pos : n≠0 := by omega
  have orig : p .memorySize>p .fileSize := by omega
  simp only [Layout.roundUp,pg,if_false] at samePage
  have frame (k : Nat) := outside (p .address+p .fileSize) (p .address+n) k a (by omega) keep
  cases opened <;> by_cases writable : p .flags &&& 2 = 0 <;>
    simp [initialByte,activePages,loadPages,fileSizeAt,positive,pos,orig,bss,samePage,writable,frame]
end GrantedPool
