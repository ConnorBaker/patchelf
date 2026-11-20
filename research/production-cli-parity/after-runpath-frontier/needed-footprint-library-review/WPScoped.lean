import Std.Tactic.Do
open Std.Do Std.Tactic
variable {ε α β : Type}

theorem observedExcept (m : Except ε α) :
    ⦃⌜True⌝⦄ m ⦃post⟨fun a => ⌜m = .ok a⌝,fun e => ⌜m = .error e⌝⟩⦄ := by
  cases m <;> exact fun _ => rfl

theorem bind_ok {m : Except ε α} {k : α → Except ε β} (h : (m >>= k) = .ok x) :
    ∃ a, m = .ok a ∧ k a = .ok x := by
  apply Except.of_wp_eq h (fun y => y = .ok x → ∃ a, m = .ok a ∧ k a = .ok x) ?_ rfl
  have first := observedExcept m
  have next (a : α) := observedExcept (k a)
  mvcgen [first, next] <;> mleave <;> grind
