import Clients
import Init.Internal.Order.Basic
open Lean.Order
open Editor Header Dynamic FileReading
open private Image from Editor.Dynamic
namespace Comparison
def PreservesSuccess (older newer : Option α) := ∀ v, older = some v → newer = some v
/-- Core's information order on Option is exactly positive admission with the same result. -/
theorem flat_iff (a b : Option α) : a ⊑ b ↔ PreservesSuccess a b := by
  constructor
  · intro h x hx
    change FlatOrder.rel (b := (none : Option α)) a b at h
    cases h with | bot => contradiction | refl => exact hx
  · intro h
    cases a with
    | none => exact FlatOrder.rel.bot
    | some x => rw [h x rfl]; exact FlatOrder.rel.refl
theorem identical (x : Option α) : PreservesSuccess x x := fun _ h => h
theorem unit {a b : Option α} [Subsingleton α] (ok : a.isSome → b.isSome) : PreservesSuccess a b := by
  intro x hx
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (ok (hx ▸ rfl))
  simpa only [Subsingleton.elim y x] using hy
theorem bindBoth {a b : Option α} {f g : α → Option β} (ha : PreservesSuccess a b)
    (tails : ∀ x, PreservesSuccess (f x) (g x)) : PreservesSuccess (a >>= f) (b >>= g) :=
  (flat_iff ..).1 <| PartialOrder.rel_trans
    (MonoBind.bind_mono_left ((flat_iff ..).2 ha))
    (MonoBind.bind_mono_right fun x => (flat_iff ..).2 (tails x))

theorem bindSame {a : Option α} {f g : α → Option β} (h : ∀ x, PreservesSuccess (f x) (g x)) :
    PreservesSuccess (a >>= f) (a >>= g) := bindBoth (identical a) h

theorem pathNs {src raw i g ns path room free fresh} :
    PreservesSuccess (PriorNix.fittingNames src raw i g ns path room free fresh)
      (FitPath.fittingNames src raw i g ns path room free fresh) :=
    unit (fitting_includes src raw i g ns path room free fresh)
theorem pathRows {src ws path} : PreservesSuccess (PriorWheel.retainedPath src ws path)
    (Wheel.retainedPath src ws path) := unit (wheel_includes src ws path)

end Comparison
