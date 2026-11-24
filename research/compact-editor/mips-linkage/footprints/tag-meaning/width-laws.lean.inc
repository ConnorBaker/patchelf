namespace Width
set_option maxHeartbeats 2000000 in
theorem same32 (f : Editor.Header.Format) (m k n : Nat) (h : f.wide = false) :
    widths f m k n = relocWidth f m k n := by
  unfold widths relocWidth
  simp only [h, Bool.not_false, ↓reduceIte]
  split
  all_goals simp_all [require, pure, throw] <;> try rfl
  rw [ite_eq_right (by grind), ite_eq_right (by grind)]
  rfl

set_option maxHeartbeats 2000000 in
theorem same64 (f : Editor.Header.Format) (m k n : Nat) (h : f.wide = true) :
    widths f m k n = relocWidth f m k n := by
  unfold widths relocWidth
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> try rfl
  split <;> try rfl
  congr 1
  funext _
  split <;> simp_all <;> try rfl <;> try grind

theorem sameWidth (f : Editor.Header.Format) (m k n : Nat) : widths f m k n = relocWidth f m k n := by
  cases h : f.wide with
  | false => exact same32 _ _ _ _ h
  | true => exact same64 _ _ _ _ h
#print axioms sameWidth
end Width
