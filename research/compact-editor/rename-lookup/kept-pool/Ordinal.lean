import Mathlib.Data.List.FinRange

/-- Relocation and version readers use the emitted symbol ordinal. The final audit
    subscriber instead reports the literal index. -/
theorem ordinalTransport (π : Equiv.Perm (Fin n)) (rows : Fin n → α) (i : Fin n) :
    (rows ∘ π.symm) (π i) = rows i ∧
    List.Perm (List.ofFn (rows ∘ π.symm)) (List.ofFn rows) ∧
    ((π i).val = i.val ↔ π i = i) := by
  exact ⟨by simp, Equiv.Perm.ofFn_comp_perm π.symm rows, Fin.val_inj⟩
