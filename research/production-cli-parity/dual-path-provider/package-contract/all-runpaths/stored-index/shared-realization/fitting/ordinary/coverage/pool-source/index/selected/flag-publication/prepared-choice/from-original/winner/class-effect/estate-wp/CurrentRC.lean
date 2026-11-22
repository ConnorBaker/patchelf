import Std.WP.Monad.Instances
open Std.WP

namespace ClassWP
abbrev World := Void IO.RealWorld

def state (x : IO α) : EStateM IO.Error World α := fun w =>
  match x w with
  | .ok a u => .ok a u
  | .error e u => .error e u

def Holds (x : IO α) (ok : α → World → Prop) (err : IO.Error → World → Prop) (w : World) : Prop :=
  wp (state x) ok err w

example : WPMonad (EStateM IO.Error World) (World → Prop) (IO.Error → World → Prop) := inferInstance
example : True := by
  fail_if_success have := (inferInstance : WPMonad IO (World → Prop) (IO.Error → World → Prop))
  trivial

theorem holds (x : IO α) (ok : α → World → Prop) (err : IO.Error → World → Prop) (w : World) :
    Holds x ok err w ↔ match x w with | .ok a u => ok a u | .error e u => err e u := by
  cases h : x w <;> simp [Holds, wp, WP.trans, state, h]

theorem bind_holds (x : IO α) (k : α → IO β) (ok : β → World → Prop)
    (err : IO.Error → World → Prop) (w : World) :
    Holds (x >>= k) ok err w ↔ Holds x (fun a => Holds (k a) ok err) err w := by
  simp only [holds]
  change (match EST.bind x k w with | .ok a u => ok a u | .error e u => err e u) ↔ _
  cases h : x w <;> simp [EST.bind,h]
end ClassWP
