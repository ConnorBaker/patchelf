theorem isEqv_pairs (old fresh : List α) (r : α → α → Bool) :
    old.isEqv fresh r = true ↔
    old.length=fresh.length ∧ ∀ p ∈ old.zip fresh, r p.1 p.2=true := by
  induction old generalizing fresh with
  | nil => cases fresh <;> simp [List.isEqv]
  | cons a old ih =>
    cases fresh with
    | nil => simp [List.isEqv]
    | cons b fresh => simp [List.isEqv, ih, and_left_comm]

example : ([4,4].isEqv [4] (· == ·)) = false := rfl
example : ([4,4].zip [4]).all (fun (a,b) => a==b) = true := rfl

theorem isEqv_from_zip (a b : List α) (r : α → α → Bool)
    (len : a.length=b.length) (all : ∀ p ∈ a.zip b, r p.1 p.2=true) : a.isEqv b r=true := by
  rw [List.isEqv_eq_decide, dif_pos len, decide_eq_true_eq]
  intro i hi
  have bound : i < (a.zip b).length := by simpa [List.length_zip, len] using (len ▸ hi : i<b.length)
  simpa only [List.getElem_zip] using all _ (List.getElem_mem bound)
