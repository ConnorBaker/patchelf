import Lean
import OpaqueElection
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name,_) in env.constants.toList do
    if name.toString.splitOn "." |>.contains "OpaqueElection" then
      count := count+1
      let axioms ← collectAxioms name
      unless axioms.all (fun ax => #[`propext,`Classical.choice,`Quot.sound].contains ax) do
        throwError "unexpected axiom in {name}: {axioms}"
  logInfo m!"all owned declarations standard-only: {count}"
