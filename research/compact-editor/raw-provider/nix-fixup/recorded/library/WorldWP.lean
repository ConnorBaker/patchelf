import Recorded
import Std.WP.Triple.SpecLemmas
open Std.WP Lean.Order Editor.SearchPath
namespace RecordedLibrary
abbrev World := Void IO.RealWorld
/-- Interpret both constructors of the actual IO result at the same real world. -/
def asState (action : IO α) : EStateM IO.Error World α := fun w => match action w with
  | .ok a t => .ok a t
  | .error e t => .error e t

theorem statePure (a : α) : asState (pure a) = pure a := rfl

theorem stateBind (a : IO α) (k : α → IO β) :
    asState (a >>= k) = asState a >>= fun x => asState (k x) := by
  funext w
  cases h : a w with
  | ok v t => change (match (EST.bind a k) w with | .ok v t => EStateM.Result.ok v t | .error e t => EStateM.Result.error e t) = _
              simp [EST.bind,h,asState,bind,EStateM.bind]
  | error e t => change (match (EST.bind a k) w with | .ok v t => EStateM.Result.ok v t | .error e t => EStateM.Result.error e t) = _
                 simp [EST.bind,h,asState,bind,EStateM.bind]

theorem worldWP (a : IO α) (v : α) (w target : World) :
    wp (asState a) (fun x t => x = v ∧ t = target) (fun _ _ => False) w ↔ a w = .ok v target := by
  simp only [WP.wp, WP.trans, asState]
  cases h : a w <;> simp

theorem stateClient (src path : ByteArray) (eligible : ByteArray → StateM Nat Bool)
    (s : Nat) (ns prefixes : List ByteArray) (w t : World)
    (opens : Recorded.Opened src (Recorded.answerM eligible s path ns prefixes).2.2 w t) :
    wp (asState (shrink (fun p => provider src p none) path ns prefixes none))
      (fun x u => x = (shrink eligible path ns prefixes none s).1 ∧ u = t) (fun _ _ => False) w :=
  (worldWP ..).2 (Recorded.selectedM src path eligible s ns prefixes opens)

theorem idClient (src path : ByteArray) (eligible : ByteArray → Bool)
    (ns prefixes : List ByteArray) (w t : World)
    (opens : Recorded.Opened src (Recorded.answer eligible path ns prefixes).2 w t) :
    wp (asState (shrink (fun p => provider src p none) path ns prefixes none))
      (fun x u => x = shrink (m := Id) eligible path ns prefixes ∧ u = t) (fun _ _ => False) w :=
  (worldWP ..).2 (Recorded.selected src path eligible ns prefixes opens)
#print axioms worldWP
end RecordedLibrary
