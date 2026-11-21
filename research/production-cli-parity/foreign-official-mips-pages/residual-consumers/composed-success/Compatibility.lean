import Previous
namespace Patchelf.Elf.ClassView
attribute [local irreducible] view View.dynamicStrings StoredRunpath.setWithCapacity
  StoredRunpath.samePath replaceSlot insertDynamicString retainedPathStorage linuxMips32
  appendedPath mipsPathVersions mipsPathSource View.setInterpreter retainMipsRoles
  mipsPathObjects retainRuntimeRelocations need
private def SuccessLE (x y : Except String ByteArray) := ∀ out, x = .ok out → y = .ok out
private theorem refl_success (x) : SuccessLE x x := fun _ h => h
private theorem bind_success {α} (x : Except String α) (f g : α → Except String ByteArray)
    (h : ∀ a, SuccessLE (f a) (g a)) : SuccessLE (x >>= f) (x >>= g) := by
  cases x with
  | error e => intro out h; cases h
  | ok a => exact h a
private theorem not_bool (b : Bool) : ((!b) = true) → b = false := by cases b <;> decide
private theorem ite_success (c : Prop) [Decidable c] (x y z : Except String ByteArray)
    (yes : c → SuccessLE x z) (no : ¬c → SuccessLE y z) :
    SuccessLE (if c then x else y) z := by
  by_cases h : c
  · simpa only [if_pos h] using yes h
  · simpa only [if_neg h] using no h
private theorem rescue (x : Except String ByteArray) (f : String → Except String ByteArray) :
    SuccessLE x (match x with | .ok a => pure a | .error e => f e) := by
  cases x with
  | error e => intro out h; cases h
  | ok a => exact refl_success _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
private theorem prior_le : SuccessLE (priorSetClassPath input text force interp page keepOld)
    (setClassPath input text force interp page keepOld) := by
  delta priorSetClassPath setClassPath
  delta priorSetClassPath.match_4 storedPathIndices.match_3
  dsimp only
  apply bind_success
  intro v
  try dsimp only
  split
  case' isTrue =>
    cases hs : StoredRunpath.setWithCapacity v input text
    case' error e =>
      try simp only [hs, pure_bind]
      try dsimp only
      split
      case' isTrue => exact refl_success _
      case' isFalse =>
        try simp only [pure_bind]
        apply bind_success
        intro refs
        try dsimp only
    case' ok a => try simp only [hs]; exact refl_success _
  case' isFalse =>
    try simp only [pure_bind]
    apply bind_success
    intro refs
    try dsimp only
  all_goals
    split
    case' isFalse => exact refl_success _
    case' isTrue =>
      cases interp
      case' none => try simp only [pure_bind]
      case' some ip =>
        try dsimp only
        split
        case' isTrue => try simp only [pure_bind]
        case' isFalse => apply bind_success; intro source; try dsimp only
  all_goals
    split <;> (try simp only [*])
  all_goals first | exact refl_success _ | skip
  all_goals
    apply ite_success
    case' yes =>
      intro hc
      have pair := hc
      rw [Bool.and_eq_true] at pair
      have he := pair.1
      have ha := not_bool _ pair.2
      simp only [ha, Bool.false_eq_true, ite_false, pure_bind, he, ite_true]
      exact refl_success _
    case' no =>
      intro hc
      try simp only [pure_bind]
      apply ite_success
      case' yes =>
        intro ha
        simp only [ha, ite_true, pure_bind]
        exact rescue _ _
      case' no =>
        intro ha
        intro out h
        cases h
/-- Exact success-domain inclusion, with no source or request restriction. -/
theorem prior_success (h : priorSetClassPath input text force interp page keepOld = .ok out) :
    setClassPath input text force interp page keepOld = .ok out :=
  prior_le out h
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.prior_success
