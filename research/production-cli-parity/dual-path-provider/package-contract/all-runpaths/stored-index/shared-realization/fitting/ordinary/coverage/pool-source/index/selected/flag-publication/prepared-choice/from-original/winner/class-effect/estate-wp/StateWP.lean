import Std.Do.WP.SimpLemmas
open Std.Do
namespace ClassWP
abbrev World := Void IO.RealWorld

def state (x : IO α) : EStateM IO.Error World α := fun w =>
  match x w with
  | .ok a u => .ok a u
  | .error e u => .error e u

def Holds (x : IO α) (ok : α → World → Prop) (err : IO.Error → World → Prop) (w : World) : Prop :=
  (wp⟦state x⟧ post⟨fun a u => ⌜ok a u⌝, fun e u => ⌜err e u⌝⟩ w).down

theorem holds (x : IO α) (ok : α → World → Prop) (err : IO.Error → World → Prop) (w : World) :
    Holds x ok err w ↔ (match x w with | .ok a u => ok a u | .error e u => err e u) := by
  cases h : x w <;> simp [Holds, state, wp, PredTrans.apply, EStateM.run, h]

theorem bind_state (x : IO α) (k : α → IO β) :
    state (x >>= k) = (state x >>= fun a => state (k a)) := by
  funext w
  change (match EST.bind x k w with | .ok a u => _ | .error e u => _) = EStateM.bind _ _ w
  cases h : x w <;> simp [EST.bind, EStateM.bind, state, h]

theorem bind_holds (x : IO α) (k : α → IO β) (ok : β → World → Prop)
    (err : IO.Error → World → Prop) (w : World) :
    Holds (x >>= k) ok err w ↔ Holds x (fun a => Holds (k a) ok err) err w := by
  simp only [Holds, bind_state, WP.bind]
  rfl'
end ClassWP
