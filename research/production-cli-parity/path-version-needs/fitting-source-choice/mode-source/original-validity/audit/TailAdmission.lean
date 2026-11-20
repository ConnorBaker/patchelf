import CanonicalSource
open Patchelf Patchelf.Elf ClassView StoredNeeded
namespace OriginalComparison.ModeImage

theorem zero_license (valid : Licensed src ws []) (fit : pos ≤ src.size) :
    Licensed src ws [⟨pos,0⟩] := by
  refine ⟨valid.1,?_⟩
  intro s mem
  have eq : s = ⟨pos,0⟩ := by simpa only [List.mem_singleton] using mem
  subst s
  refine ⟨by simpa using fit,?_⟩
  intro w _ j lo hi
  change pos ≤ w.1.pos+j at lo
  change w.1.pos+j < pos+0 at hi
  omega

/-- Exactly the three geometry guards and newly added suffix guard in
    qualifyCanonical, specialized to its old tail assignment width. -/
theorem tail_guards (valid : Licensed src ws []) (area : Span) (lo n : Nat)
    (old : lo ≤ area.len ∧ area.pos+area.len ≤ src.size ∧ n < area.len-lo) :
    (lo+(area.len-lo) ≤ area.len ∧ area.pos+area.len ≤ src.size ∧ n < area.len-lo) ∧
    Licensed src ws [⟨area.pos+lo+(area.len-lo),area.len-(lo+(area.len-lo))⟩] := by
  have endAt : lo+(area.len-lo)=area.len := Nat.add_sub_of_le old.1
  refine ⟨by simpa only [endAt] using And.intro (Nat.le_refl area.len) old.2,?_⟩
  simpa only [endAt,Nat.sub_self,Nat.add_assoc] using zero_license valid old.2.1

/-- Under the already checked common schedule and source bounds, the remaining
    suffix condition is precisely agreement at scheduled bytes that hit it. -/
theorem suffix_license_iff (valid : Licensed src ws []) (suffix : Span)
    (fit : suffix.pos+suffix.len ≤ src.size) :
    Licensed src ws [suffix] ↔
      ∀ w ∈ ws, ∀ j : Fin w.2.size, suffix.pos ≤ w.1.pos+j →
        w.1.pos+j < suffix.pos+suffix.len → src[w.1.pos+j]? = some w.2[j.val] := by
  constructor
  · intro lic
    exact (lic.2 suffix (by simp)).2
  · intro agree
    refine ⟨valid.1,?_⟩
    intro s mem
    have eq : s = suffix := by simpa only [List.mem_singleton] using mem
    subst s
    exact ⟨fit,agree⟩
end OriginalComparison.ModeImage
#print axioms OriginalComparison.ModeImage.tail_guards
#print axioms OriginalComparison.ModeImage.suffix_license_iff
