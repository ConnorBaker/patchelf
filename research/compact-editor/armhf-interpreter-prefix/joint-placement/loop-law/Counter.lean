import YieldList
private def step (x b : Nat) : Except Unit (ForInStep Nat) :=
  if x = 5 ∧ b = 0 then .ok (.yield b) else .error ()

example : forIn [5] 0 step = .ok 0 := by
  apply forIn_yield_self
  intro x hx; simp_all [step]; rfl

example : step 6 0 = .error () ∧ step 5 1 = .error () := ⟨rfl,rfl⟩
