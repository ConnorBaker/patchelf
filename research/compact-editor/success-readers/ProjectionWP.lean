import Std.WP
open Std.WP

example {α ε : Type} {P : α → Prop} (action : Except ε (Subtype P)) {out : α}
    (success : Subtype.val <$> action = .ok out) : P out := by
  apply (Except.of_eq_wp success (fun r => r = .ok out → P out) ?_) rfl
  cases action with
  | error _ => exact fun h => nomatch h
  | ok a => exact fun h => Except.ok.inj h ▸ a.property

example {α ε : Type} (act : Except ε α) (normal : α → Prop) (failure : ε → Prop) :
    Triple act ((∀ a, normal a) ∧ (∀ e, failure e)) normal failure :=
  ⟨by cases act with
      | ok a => exact fun h => h.1 a
      | error e => exact fun h => h.2 e⟩
