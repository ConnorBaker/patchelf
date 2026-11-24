private theorem rowsFold [Monad m] [LawfulMonad m] (xs : List α) (z : β)
    (f : α → β → m (ForInStep β)) (g : β → α → m β)
    (h : ∀ a b, f a b = ForInStep.yield <$> g b a) :
    forIn xs z f = xs.foldlM g z := by
  have same : f = fun a b => ForInStep.yield <$> g b a := funext fun a => funext (h a)
  rw [same]
  simp

theorem both [Monad m] [LawfulMonad m] (hint readable : ByteArray → m Bool) (ns) (trace) :
    previous hint readable ns trace = resolve hint readable ns trace := by
  unfold previous resolve
  dsimp only
  split
  · rfl
  · congr 1
    apply rowsFold
    intro d b
    simp only [map_bind,bind_pure_comp]
    congr 1
    funext deferred
    apply congrArg (ForInStep.yield <$> ·)
    apply rowsFold
    intro lib cache
    cases deferred <;> simp [map_bind]
    congr 1
    funext hit
    cases hit <;> simp
end Editor.ResolutionSearch
