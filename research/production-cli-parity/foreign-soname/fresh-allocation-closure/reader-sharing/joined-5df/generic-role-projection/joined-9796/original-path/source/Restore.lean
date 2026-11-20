import Patchelf.Elf.StoredRunpathRemoval
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.StoredNeeded

/-- Restoring original bytes of any fitting span on the emitted file is
compatible with every retained original read. The span may overlap them. -/
theorem restore_licensed (h : Licensed src ws reads) (fit : s.pos+s.len ≤ src.size)
    (sub : ∀ r ∈ frame, r ∈ reads ∨ (r.pos+r.len ≤ src.size ∧
      (r.pos+r.len ≤ s.pos ∨ s.pos+s.len ≤ r.pos))) :
    Licensed (emit src ws) [(s,s.bytes src)] frame := by
  have len : (s.bytes src).size = s.len := by
    simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left fit]
  constructor
  · intro w member
    obtain rfl := List.mem_singleton.mp member
    refine ⟨by simpa using fit,len.symm,?_⟩
    intro i
    simp [assigned]
  · intro r member
    rcases sub r member with retained | ⟨bound,apart⟩
    · have bound := (h.2 r retained).1
      refine ⟨by simpa using bound,?_⟩
      intro w memberW
      obtain rfl := List.mem_singleton.mp memberW
      intro i lo hi
      change r.pos ≤ s.pos+i.val at lo
      change s.pos+i.val < r.pos+r.len at hi
      have same := (ByteArray.extract_eq_extract_iff_getElem (by simpa using bound) bound).1
        (emit_read h retained)
      have value := same (s.pos+i.val-r.pos) (by omega)
      have k : r.pos+(s.pos+i.val-r.pos)=s.pos+i.val := by omega
      have within : s.pos+i.val < src.size := by omega
      change (emit src ws)[s.pos+i.val]? = some ((s.bytes src)[i.val])
      rw [getElem?_pos _ _ (by simpa using within),Option.some.injEq]
      simpa [Span.bytes,ByteArray.getElem_extract,k] using value
    · refine ⟨by simpa using bound,?_⟩
      intro w mem
      obtain rfl := List.mem_singleton.mp mem
      intro i lo hi
      change r.pos ≤ s.pos+i.val at lo
      change s.pos+i.val < r.pos+r.len at hi
      have boundI : i.val < s.len := Nat.lt_of_lt_of_eq i.isLt len
      omega
end Patchelf.Elf.StoredNeeded
