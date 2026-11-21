def original (r : Except String α) : Except String {v // r=.ok v} := match r with
  | .ok x => .ok ⟨x,rfl⟩
  | .error why => .error why

def attached (r : Except String α) : Except String {v // r=.ok v} := MonadAttach.attach r
theorem identical {α : Type u} (r : Except String α) : original r = attached r := by cases r <;> rfl
#print axioms identical
