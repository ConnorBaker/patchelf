private theorem traverse [Monad m] [LawfulMonad m] {α β : Type}
    (xs : List α) (s : β) (old : α → β → m (ForInStep β)) (step : β → α → m β)
    (same : ∀ a s, old a s = ForInStep.yield <$> step s a) :
    forIn xs s old = xs.foldlM step s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [List.forIn_cons, List.foldlM_cons, same, ih, bind_map_left]

theorem same [Monad m] [LawfulMonad m] (probe : ByteArray → m Bool) (path : ByteArray)
    (needed prefixes : List ByteArray) (trace : Option (ByteArray → m Unit)) :
    priorShrink probe path needed prefixes trace = shrink probe path needed prefixes trace := by
  unfold priorShrink shrink
  dsimp only
  rw [traverse (components path prefixes.isEmpty) (needed,#[]) _ (selectDir probe prefixes trace) (by
    intro dir s
    unfold selectDir
    dsimp only
    cases rel : ((prefixes.isEmpty || !dir.isEmpty) && dir[0]? != some 47) <;>
      cases allow : (prefixes.isEmpty || prefixes.any (fun p => dir.extract 0 p.size == p)) <;>
      cases trace <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ↓reduceIte,map_pure,map_bind]
    all_goals first | rfl | (congr 1; funext rest; split <;> simp))]
  congr 1
  funext s
  cases h : prefixes.isEmpty <;> simp [render]
  split <;> rfl
#synth LawfulMonad IO
#print axioms same
end Editor.SearchPath
