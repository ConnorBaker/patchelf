import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded

theorem terminator_available (src text : ByteArray) (s : Span) (ws : Words) (reads : List Span)
    (h : Licensed src ws reads) (member : (s,text.push 0) ∈ ws) :
    (src[s.pos+text.size]? == some 0 || !reads.any (·.overlaps ⟨s.pos+text.size,1⟩)) = true := by
  by_cases held : reads.any (·.overlaps ⟨s.pos+text.size,1⟩) = true
  · obtain ⟨r,hr,hit⟩ := List.any_eq_true.mp held
    simp [Span.overlaps] at hit
    let last : Fin (text.push 0).size := ⟨text.size,by simp [ByteArray.size_push]⟩
    have cell := (h.2 r hr).2 _ member last (by dsimp [last]; omega) (by dsimp [last]; omega)
    have code : (text.push 0)[text.size]'last.isLt = 0 := by
      change (text.data.push (0 : UInt8))[text.data.size] = 0
      exact Array.getElem_push_eq
    simp [show src[s.pos+text.size]? = some 0 by simpa [last,code] using cell]
  · simp [held]

#print axioms terminator_available
