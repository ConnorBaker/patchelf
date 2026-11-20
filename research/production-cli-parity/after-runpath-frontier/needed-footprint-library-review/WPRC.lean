import Std.WP
open Std.WP Lean.Order
set_option experimental.vcgen true
variable {ε α β : Type}
private theorem observedExcept (m : Except ε α) :
    Triple m True (fun a => m = .ok a) (fun e => m = .error e) := by
  constructor
  cases m <;> intro _ <;> rfl
example {m : Except ε α} {k : α → Except ε β} (h : (m >>= k) = .ok x) :
    ∃ a, m = .ok a ∧ k a = .ok x := by
  let p := fun y : Except ε β => y = .ok x → ∃ a, m = .ok a ∧ k a = .ok x
  apply Except.of_eq_wp h p ?_ rfl
  have total : Triple (m >>= k) True (fun a => p (.ok a)) (fun e => p (.error e)) := by
    have first := observedExcept m
    have next (a : α) := observedExcept (k a)
    vcgen [first,next] <;> simp [p] <;> grind
  exact total.le_wp trivial
