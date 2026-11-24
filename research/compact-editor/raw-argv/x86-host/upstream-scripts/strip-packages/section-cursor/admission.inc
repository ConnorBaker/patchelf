theorem before (v src pool page reads move) :
    choose (fun f => f false) v src pool page reads move = incumbent v src pool page reads move := rfl
theorem after (v src pool page reads move) :
    place v src pool page reads move = choose (fun f => f true <|> f false) v src pool page reads move := rfl
private theorem finish_ok {p q : Except String Writes} {old : Writes} (h : q = .ok old) :
    (p <|> q).isOk := by cases p <;> simp [h] <;> rfl
set_option maxHeartbeats 1000000
theorem carries (v src pool page reads move old) (admitted : incumbent v src pool page reads move = .ok old) :
    (place v src pool page reads move).isOk := by
  rw [after]
  rw [← before] at admitted
  unfold choose at *
  split at admitted <;> rename_i eqs <;> simp only [eqs, ↓reduceIte] at *
  · rfl
  · cases reads with
    | none =>
      cases hq : (Image.placementReads v) src with
      | error msg => simp [hq, bind, Except.bind] at admitted
      | ok ms =>
        simp only [hq, bind, Except.bind] at *
        cases ms with
        | mk m spans =>
          cases move <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at *
          all_goals repeat' first | exact finish_ok admitted | rfl | split <;> rename_i hh <;> try simp only [hh] at admitted
    | some ms =>
      cases ms with
      | mk m spans =>
        simp only [pure, Except.pure, bind, Except.bind] at *
        cases move <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at *
        all_goals repeat' first | exact finish_ok admitted | rfl | split <;> rename_i hh <;> try simp only [hh] at admitted
#print axioms carries
end Admission
