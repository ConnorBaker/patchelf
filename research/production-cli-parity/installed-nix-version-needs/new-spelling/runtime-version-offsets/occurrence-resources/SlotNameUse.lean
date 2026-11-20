import VersionNameUse

open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace VersionNameUse

/-- A fixed-layout slot carries its source write licence. A name can be
    disjoint from that write, or overlap it with equal registered bytes. -/
theorem slot_retains (slot : VersionSlot src) (pool : Span) (index : Nat) (name : ByteArray)
    (bounds : pool.pos+pool.len ≤ src.size)
    (seen : (StringTable.mk (pool.bytes src)).lookup index = some name)
    (registered : let s := versionNameSpan pool index name
      s ∈ slot.reads ∨ s.overlaps slot.span = false) :
    (StringTable.mk (pool.bytes (emit src [(slot.span,slot.bytes)]))).lookup index = some name := by
  let s := versionNameSpan pool index name
  have old := slot.licensed
  rcases registered with member | disjoint
  · exact retained bounds seen old member
  · apply retained (reads := [s]) bounds seen ⟨old.1,?_⟩ (by simp [s])
    intro area mem
    obtain rfl : area = s := by simpa using mem
    have length := (Patchelf.Research.VerdefPath.lookup_support seen).1
    simp only [Span.bytes,ByteArray.size_extract] at length
    refine ⟨by dsimp [s,versionNameSpan]; omega,?_⟩
    intro w hw k lo hi
    have eq : w = (slot.span,slot.bytes) := by simpa using hw
    subst w
    have room := (old.1 (slot.span,slot.bytes) (by simp)).2.1
    have hk := k.isLt
    dsimp only at room lo hi hk
    have over : s.overlaps slot.span = true := by
      simp only [Span.overlaps,Bool.and_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq]
      omega
    have impossible : false = true := disjoint.symm.trans over
    contradiction

end VersionNameUse
#print axioms VersionNameUse.slot_retains
