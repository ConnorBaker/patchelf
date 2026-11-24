private theorem attached {α β : Type} (a : E α) (k : {x // a = .ok x} → E β) (j : α → E β)
    (h : ∀ x, k x = j x.val) : witness a >>= k = a >>= j := by
  cases a with
  | error _ => rfl
  | ok x => exact h ⟨x,rfl⟩

set_option maxHeartbeats 2000000 in
theorem realize_plan_eq (src request page keep) : realize src request page keep = formerRealize src request page keep := by
  have same {α β} (s : E α) {k j : α → E β} (h : ∀ a, k a = j a) : s >>= k = s >>= j :=
    congrArg (s >>= ·) (funext h)
  simp only [realize,formerRealize,nameAssignment,bind_assoc,pure_bind]
  iterate 5 (apply same; intro x)
  apply attached
  intro x
  rfl
#print axioms realize_plan_eq

end Editor.Dynamic
