private theorem admission (b : ByteArray) :
    priorCheck b = .ok () ↔ check b = .ok () := by
  unfold priorCheck priorId check
  dsimp only
  split <;> split <;> grind

#print axioms admission
