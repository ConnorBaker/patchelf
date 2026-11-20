import RoleLaw
import Lean
open Lean Elab Command
run_cmd do
  let some stem := (← getEnv).constants.toList.find? (fun ⟨n,_⟩ => n.toString.endsWith ".client_at_ordinal")
    | throwError "missing complete private import"
  let a ← collectAxioms stem.1
  let b ← collectAxioms (Name.str stem.1.getPrefix "client_after_reorder")
  let std := [`propext,`Classical.choice,`Quot.sound]
  unless (a ++ b).all std.contains do throwError m!"extra axioms {a} {b}"
  logInfo m!"actual selector laws {a} {b}"
