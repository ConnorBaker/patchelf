import Snapshot
import Std.WP
import Lean.Elab.Tactic.Do.Attr
open Std.Do Editor.ResolutionSearch

@[spec] theorem hintSpec (s : Snapshot P names hint readable) (member : d ∈ directories names) :
    Triple (FileWP.result (searchHint d)) (fun w => ⌜P w⌝)
      post⟨fun b t => ⌜b = hint d ∧ P t⌝, fun _ _ => ⌜False⌝⟩ :=
  (FileWP.preserves _ _ _).mpr (s.directory d member)

example : True := by
  let _ : WPMonad (EStateM IO.Error (Void IO.RealWorld)) _ := inferInstance
  fail_if_success let _ : WPMonad IO (.except IO.Error (.arg (Void IO.RealWorld) .pure)) := inferInstance
  trivial

open Std.WP in
example : True := by
  let _ : Std.WP.WPMonad (EStateM IO.Error (Void IO.RealWorld))
      (Void IO.RealWorld → Prop) (IO.Error → Void IO.RealWorld → Prop) := inferInstance
  fail_if_success
    let _ : Std.WP.WPMonad IO
      (Void IO.RealWorld → Prop) (IO.Error → Void IO.RealWorld → Prop) := inferInstance
  trivial
