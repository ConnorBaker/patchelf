import Finalizers
import Std.WP.Monad
import Std.WP.Triple

open Std.WP Finalizers
namespace CallbackEffect

/-- Execute the two reads or callbacks in their respective processes. -/
def both (x : StateM σ PUnit) (y : StateM τ PUnit) : StateM (σ × τ) PUnit :=
  fun (s,t) => (⟨⟩, (x.run s).2, (y.run t).2)

theorem earlier (call₁ : α → StateM σ PUnit) (call₂ : α → StateM τ PUnit)
    (cells : List (StateM σ α × StateM τ α)) (R : σ × τ → Prop)
    (each : ∀ p ∈ cells, ⦃R⦄ both (p.1 >>= call₁) (p.2 >>= call₂) ⦃fun _ => R⦄) :
    ⦃R⦄ both (run call₁ (cells.map Prod.fst)) (run call₂ (cells.map Prod.snd)) ⦃fun _ => R⦄ := by
  induction cells with
  | nil => exact ⟨fun _ h => h⟩
  | cons p ps ih =>
    simp only [List.map_cons, prepend]
    refine ⟨fun st h => ?_⟩
    exact (each p List.mem_cons_self).le_wp _ ((ih fun q hq => each q (List.mem_cons_of_mem p hq)).le_wp st h)

/-- The glibc legacy read can skip its call if its elected entry has disappeared. -/
theorem lateCall (call₁ : α → StateM σ PUnit) (call₂ : α → StateM τ PUnit)
    (cells : List (StateM σ α × StateM τ α)) (R : σ × τ → Prop)
    (legacy : σ → Option α) (head : τ → α) (initial : σ × τ) (start : R initial)
    (each : ∀ p ∈ cells, ⦃R⦄ both (p.1 >>= call₁) (p.2 >>= call₂) ⦃fun _ => R⦄)
    (agree : ∀ s t, R (s,t) → legacy s = some (head t)) :
    legacy ((run call₁ (cells.map Prod.fst)).run initial.1).2 =
      some (head ((run call₂ (cells.map Prod.snd)).run initial.2).2) :=
  agree _ _ ((earlier _ _ _ R each).le_wp initial start)

end CallbackEffect
