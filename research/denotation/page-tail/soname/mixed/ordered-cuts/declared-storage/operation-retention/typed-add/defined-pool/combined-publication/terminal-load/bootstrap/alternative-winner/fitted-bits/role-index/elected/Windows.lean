import StringReads
open Patchelf Elf Research.VerdefPath

/-- Both successful ELF C-string references observe their first NUL inclusively. -/
theorem commonEnd {pool a b : ByteArray} (left : (StringTable.mk pool).lookup i = some a)
    (right : (StringTable.mk pool).lookup j = some b) :
    (i ≤ j+b.size ∧ j ≤ i+a.size) ↔ i+a.size = j+b.size := by
  obtain ⟨_,li,_,ln⟩ := lookup_support left
  obtain ⟨_,rj,_,rn⟩ := lookup_support right
  constructor
  · intro ⟨lo,hi⟩
    by_cases lt : i+a.size < j+b.size
    · exact False.elim (rn _ hi lt li)
    by_cases gt : j+b.size < i+a.size
    · exact False.elim (ln _ lo gt rj)
    omega
  · omega
#print axioms commonEnd
