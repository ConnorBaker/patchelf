import Init.Control.Except

namespace CheckedLayout

/-- Each branch includes the layout's full observation checks. -/
def choose (reuse : Except ε α) (ordinary : Unit → Except ε α) : Except ε α :=
  match reuse with
  | .ok y => .ok y
  | .error _ => ordinary ()

theorem admits (reuse : Except ε α) (ordinary : Unit → Except ε α) :
    (∃ y, choose reuse ordinary = .ok y) ↔
      (∃ y, reuse = .ok y) ∨ (∃ y, ordinary () = .ok y) := by
  cases reuse <;> simp [choose]

theorem successful {reuse : Except ε α} {ordinary : Unit → Except ε α}
    (valid : α → Prop) (hr : ∀ y, reuse = .ok y → valid y)
    (ho : ∀ y, ordinary () = .ok y → valid y) (hy : choose reuse ordinary = .ok y) : valid y := by
  cases h : reuse with
  | error e => exact ho y (by simpa [choose, h] using hy)
  | ok x =>
    have xy : x = y := by simpa [choose, h] using hy
    exact xy ▸ hr x h

end CheckedLayout
