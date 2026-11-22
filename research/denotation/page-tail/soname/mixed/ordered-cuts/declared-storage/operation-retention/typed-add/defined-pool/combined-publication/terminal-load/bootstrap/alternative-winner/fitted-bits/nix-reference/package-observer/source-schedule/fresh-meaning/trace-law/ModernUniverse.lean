import Std.WP.Triple.SpecLemmas
open Std.WP
theorem invLoop {α : Type u} {β : Type v} {init : β} (xs : List α) (f : α → β → Except String (ForInStep β))
    (P : β → Prop) (step : ∀ x s, P s → ∀ y, f x s=.ok y → P (match y with | .done r | .yield r => r))
    (start : P init) (out : β) (got : forIn xs init f=.ok out) : P out := by
  have h := Spec.forIn_list_const_inv (xs:=xs) (init:=init) (f:=f) (inv:=P) (eposts:=fun _ => True) (by
    intro x s
    cases e : f x s with
    | error => exact ⟨fun _ => True.intro⟩
    | ok r => cases r <;> exact ⟨fun ok => step x s ok _ e⟩)
  rw [got] at h
  exact h.le_wp start
#print axioms invLoop
