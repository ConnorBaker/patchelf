import Traverse
namespace ObjectBlocks
theorem attains_list (xs : List α) (step : (x : α) → x ∈ xs → σ → Except String σ)
    (P : σ → Prop) (keeps : ∀ x h a b, step x h a = .ok b → P a → P b) (a b : σ)
    (hit : P a ∨ ∃ x, ∃ h : x ∈ xs, ∀ u w, step x h u = .ok w → P w)
    (result : visit xs a step = .ok b) : P b := by
  induction xs generalizing a with
  | nil => obtain rfl : a = b := Except.ok.inj result; rcases hit with h | ⟨_,h,_⟩ <;> first | exact h | contradiction
  | cons x xs ih =>
    simp only [visit,List.forIn'_cons] at result
    cases e : step x List.mem_cons_self a with
    | error why => rw [e] at result; contradiction
    | ok u =>
      rw [e] at result
      apply ih (fun y m => step y (List.mem_cons_of_mem x m))
        (fun y m => keeps y (List.mem_cons_of_mem x m)) u _ result
      rcases hit with had | ⟨y, hy, claim⟩
      · exact .inl (keeps _ _ _ _ e had)
      · rcases List.mem_cons.mp hy with rfl | rest
        · exact .inl (claim _ _ e)
        · exact .inr ⟨y,rest,claim⟩

theorem attains_range (lo hi : Nat) (step : (x : Nat) → x ∈ [lo:hi] → σ → Except String σ)
    (P : σ → Prop) (keeps : ∀ x h a b, step x h a = .ok b → P a → P b) (a b : σ)
    (hit : P a ∨ ∃ x, ∃ h : x ∈ [lo:hi], ∀ u w, step x h u = .ok w → P w)
    (result : visit [lo:hi] a step = .ok b) : P b := by
  simp only [visit,Std.Legacy.Range.forIn'_eq_forIn'_range'] at result
  apply attains_list _ _ P _ a b _ result
  · exact fun x h => keeps x _
  · rcases hit with h | ⟨x,h,force⟩
    · exact .inl h
    · refine .inr ⟨x, ?_,force⟩
      have ⟨low,high,_⟩ := h
      change lo ≤ x at low
      change x < hi at high
      simp [Std.Legacy.Range.size]
      omega
end ObjectBlocks
