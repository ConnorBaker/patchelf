import Direct
import Mathlib.Logic.Function.Basic

open PackageBinding Function

theorem directories_need_role {a b : Name} (h : a ≠ b) :
    ¬ FactorsThrough (fun x : Bool × List Name => directories x.1 x.2 [b]) Prod.snd := by
  intro factor
  exact h (List.cons.inj (factor (a := (true, [a])) (b := (false, [a])) rfl)).1

theorem binding_needs_role {w : World obj val} {env : List Name} {p : Package}
    (different : directBinding w env (true, p) ≠ directBinding w env (false, p)) :
    ¬ FactorsThrough (directBinding w env) Prod.snd :=
  fun factor => different (factor (a := (true, p)) (b := (false, p)) rfl)
