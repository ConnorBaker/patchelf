import Std.Do
open Std.Do
namespace Restored
/-- The SDK array WP rule retains membership and the successful-exception postcondition. -/
theorem resultOfLoop {α β : Type} {b v : β} (xs : Array α) (f : α → β → Except String (ForInStep β)) (P : β → Prop)
    (start : P b) (step : ∀ x∈xs, ∀ v, P v → ∀ s, f x v=.ok s → P (match s with | .yield t | .done t => t))
    (result : (forIn xs b f : Except String β)=.ok v) : P v := by
  let inv : Invariant xs.toList β (.except String .pure) := post⟨fun v => ⌜P v.2⌝,fun _ => ⌜True⌝⟩
  have h := Spec.forIn_array (m:=Except String) (xs:=xs) (init:=b) (f:=f) inv (by
    intro pre x tail eq cur
    have inside : x ∈ xs := by simp [←Array.mem_toList_iff,eq]
    cases e : f x cur with
    | error => exact fun _ => True.intro
    | ok s => cases s <;> exact fun initial => step x inside cur initial _ e)
  rw [result] at h
  exact h start
end Restored
