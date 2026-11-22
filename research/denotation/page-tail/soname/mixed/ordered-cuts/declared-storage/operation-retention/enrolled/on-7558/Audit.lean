import Lean
import Phase
import FileAll
open Lean Elab Command
run_cmd
  let env ← getEnv
  let mut count := 0
  for (n,_) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless [`Law,`Member,`Acquire,`Phase,`FileAll].contains env.header.moduleNames[i.toNat]! do continue
    for a in ← collectAxioms n do
      unless [`propext,`Quot.sound,`Classical.choice].contains a do throwError "unexpected axiom {a} in {n}"
    count := count+1
  IO.println s!"audited {count} declarations"
