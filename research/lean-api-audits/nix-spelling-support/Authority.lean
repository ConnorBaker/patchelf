import Projection
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet

def covers (s : Span) (p : Nat) : Bool := s.pos ≤ p && p < s.pos+s.len

private theorem overlap_at {i n j : Nat} {s : Span}
    (jlt : j < n) (lo : s.pos ≤ i+j) (hi : i+j < s.pos+s.len) :
    (Span.mk i n).overlaps s = true := by
  simp only [Span.overlaps,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  omega

/-- Read order and duplicate spans drop out of the actual candidate test. -/
theorem spellingIndex_of_coverage (pool text : ByteArray) (names : List ByteArray)
    (extra : List Span) (occupied : Nat → Bool)
    (coverage : ∀ p, occupied p = (spellingReads pool names ++ extra).any (fun s => covers s p)) :
    spellingIndex pool text names extra =
      (List.range (pool.size+1)).find? (fun i => i+text.size+1 ≤ pool.size &&
        (List.range (text.size+1)).all (fun j =>
          !occupied (i+j) || pool[i+j]? == (text.push 0)[j]?)) := by
  unfold spellingIndex
  dsimp only
  apply congrArg (fun p : Nat → Bool => (List.range (pool.size+1)).find? p)
  funext i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',coverage,
    List.any_eq_false, covers, Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h j hj
    by_cases eq : (pool[i+j]? == (text.push 0)[j]?) = true
    · exact Or.inr eq
    · left
      intro s hs
      by_cases bounds : s.pos ≤ i+j ∧ i+j < s.pos+s.len
      · have ov := overlap_at hj bounds.1 bounds.2
        have claim := h s hs
        rcases claim with disjoint | agrees
        · simp [ov] at disjoint
        · rcases agrees j hj with missing | unchanged
          · simp [bounds.1,bounds.2] at missing
          · exact False.elim (eq unchanged)
      · simpa using bounds
  · intro h s hs
    right
    intro j hj
    rcases h j hj with free | same
    · left
      simpa using free s hs
    · exact Or.inr same
