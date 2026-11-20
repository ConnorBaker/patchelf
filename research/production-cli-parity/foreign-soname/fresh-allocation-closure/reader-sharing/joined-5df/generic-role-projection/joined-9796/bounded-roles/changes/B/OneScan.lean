import Patchelf.Elf.StoredRunpathReader

namespace Patchelf.Elf.ClassView.StoredRunpath

theorem active_min_bind (row : Nat → Row) (i a b : Nat) :
    active row i (min a b) = (do let _ ← active row i a; active row i b) := by
  induction a generalizing b i with
  | zero => simp [active,bind,Except.bind]
  | succ a ih =>
    cases b with
    | zero =>
      simp only [Nat.min_zero,active]
      split <;> simp [bind,Except.bind,Functor.map,Except.map]
      have prev := ih (i+1) 0
      cases e : active row (i+1) a <;> simp_all [active,bind,Except.bind]
    | succ b =>
      rw [Nat.succ_min_succ]
      simp only [active]
      split
      · rfl
      · rw [ih]
        cases active row (i+1) a <;> rfl

theorem active_min_ok_iff {row : Nat → Row} {i a b : Nat} {rs : List Row} :
    active row i (min a b) = .ok rs ↔ active row i a = .ok rs ∧ active row i b = .ok rs := by
  have right (x y : Nat) (ok : active row i (min x y) = .ok rs) : active row i y = .ok rs := by
    rw [active_min_bind] at ok
    cases e : active row i x <;> simp_all [bind,Except.bind]
  constructor
  · intro ok
    exact ⟨right b a (by simpa only [Nat.min_comm b a] using ok),right a b ok⟩
  · rintro ⟨ha,hb⟩
    rw [active_min_bind,ha]
    exact hb

end Patchelf.Elf.ClassView.StoredRunpath
