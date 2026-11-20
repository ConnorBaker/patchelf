import Patchelf.Elf.StackPlacement

theorem mapM_length (f : α → Except String β) {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases ht : xs.mapM f <;> simp_all [bind, Except.bind, pure, Except.pure]
    subst ys; simp [ih]
