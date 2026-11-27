import IndependentRow
namespace IndependentNote
open Editor Editor.Header

/-- A gap leaves the entire requested width disjoint from every enrolled span in
    every original backing. -/
def Coordinate.Gap (c : Coordinate) (held : List Area) (delta : Nat) : Prop :=
  ∀ b ∈ c.views, delta+b.2.size ≤ b.1.len ∧ ∀ h ∈ held, 0 < b.2.size → 0 < h.len →
    b.1.pos + delta + b.2.size ≤ h.pos ∨ h.stop ≤ b.1.pos + delta

/-- Existence of any aligned gap implies that one begins at the original coordinate
    or at a generated boundary, even when the coordinate has several physical views. -/
theorem Coordinate.gap_boundary {c : Coordinate} (positive : 0 < step) (gap : c.Gap held (n*step)) :
    ∃ k ≤ n, c.Gap held (k*step) ∧ (k = 0 ∨ c.base+k*step ∈ c.boundaries step held) := by
  classical
  induction n with
  | zero => exact ⟨0,by omega,gap,.inl rfl⟩
  | succ n ih =>
    by_cases prev : c.Gap held (n*step)
    · obtain ⟨k,h,g,m⟩ := ih prev; exact ⟨k,by omega,g,m⟩
    refine ⟨n+1,by omega,gap,.inr ?_⟩
    have bump : (n+1)*step = n*step+step := Nat.succ_mul n step
    simp [Gap] at prev
    obtain ⟨a,b,mem,why⟩ := prev
    have ⟨fits,avoids⟩ := gap (a,b) mem
    dsimp only at fits avoids
    have smaller : n*step+b.size ≤ a.len := by omega
    obtain ⟨h,sub,width,len,edge,before⟩ := why smaller
    have bound := (avoids h sub width len).resolve_left (by omega)
    have inside : a.overlaps h := by
      simp only [Area.overlaps,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨by omega,len⟩,by omega⟩,by unfold Area.stop; omega⟩
    have right : ResolutionNote.aligned (h.stop-a.pos) step = (n+1)*step := by
      unfold ResolutionNote.aligned
      congr 1
      apply (Nat.div_eq_iff positive).mpr
      simp only [Area.stop] at *
      rw [bump] at *
      omega
    simp only [boundaries,List.mem_flatMap]
    refine ⟨(a,b),mem,h,sub,?_⟩
    simp [inside,right]
end IndependentNote
