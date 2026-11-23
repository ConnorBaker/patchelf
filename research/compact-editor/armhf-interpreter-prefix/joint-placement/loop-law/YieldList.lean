import Init.Data.List.Control

theorem forIn_yield_self [Monad m] [LawfulMonad m] (xs : List α) (b : β)
    (f : α → β → m (ForInStep β)) (h : ∀ a ∈ xs, f a b = pure (.yield b)) :
    forIn xs b f = pure b := by
  induction xs <;> simp_all [List.forIn_cons, List.mem_cons]
