private theorem get {m : Except String α} {v : α} (h : m = .ok v) :
    (witness m).toOption = some ⟨v,h⟩ := by rw [witness_ok h]; rfl
private theorem cond (p : Prop) [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]
private theorem use {f : α → Option β} {a : Option α} {v : α} (ok : a = some v) (h : f v = some x) :
    (a >>= f) = some x := by rw [ok]; exact h
