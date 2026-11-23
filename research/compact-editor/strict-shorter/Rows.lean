import Window
open Editor Header
namespace Editor.Source

private theorem bind_sim (e₁ e₂ : Except String α) (f g : α → Except String β) (r : β)
    (h : e₁ >>= f = .ok r) (v : ∀ x, e₁ = .ok x → e₂ = .ok x)
    (k : ∀ x, f x = .ok r → g x = .ok r) : e₂ >>= g = .ok r := by
  cases he : e₁ with
  | error e => simp [he,bind,Except.bind] at h
  | ok x => exact (v x he) ▸ k x (by simpa [he,bind,Except.bind] using h)

theorem entry_sim (a b : EntryWord) (size base : Nat) (p : Bool) (r : Entry)
    (hr : entry size p base a = .ok r) (map : ∀ o w q v, a o w q = .ok v → b o w q = .ok v) :
    entry size p base b = .ok r := by
  cases p <;> unfold entry at hr ⊢ <;> simp only [↓reduceIte,Bool.false_eq_true] at hr ⊢
  all_goals
    repeat' first
      | exact hr
      | apply bind_sim _ _ _ _ _ hr (fun _ => id); intro _ hr
      | apply bind_sim _ _ _ _ _ hr (map _ _ _); intro _ hr
      | split at hr <;> rename_i h <;> simp only [h,↓reduceIte] <;> assumption
      | split at hr <;> rename_i h <;> simp only [h,↓reduceIte]

theorem mapM_sim (xs : List α) (a b : α → Except String β) {out : List β}
    (h : xs.mapM a = .ok out) (sim : ∀ i ∈ xs, ∀ v, a i = .ok v → b i = .ok v) :
    xs.mapM b = .ok out := by
  induction xs generalizing out with
  | nil => exact h
  | cons x xs ih =>
    rw [List.mapM_cons] at h ⊢
    apply bind_sim _ _ _ _ _ h (sim x (by simp))
    intro y h
    apply bind_sim _ _ _ _ _ h (fun _ hv => ih hv fun _ m => sim _ (by simp [m]))
    exact fun _ => id
end Editor.Source
