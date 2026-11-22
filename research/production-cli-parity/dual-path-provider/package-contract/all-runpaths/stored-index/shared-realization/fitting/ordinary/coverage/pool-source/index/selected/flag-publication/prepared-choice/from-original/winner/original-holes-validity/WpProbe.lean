import Std.Do
open Std.Do

example : WPMonad (Except String) (.except String .pure) := inferInstance
/-- The concrete 4.29.1 IO program has equivalence of the real token and its EST.Out. -/
example : IO α = EST IO.Error IO.RealWorld α := rfl

/--
error: failed to synthesize
  WPMonad IO ?m.1

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs (error) in
#synth WPMonad IO _
