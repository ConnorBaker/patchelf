import Lean
import PoolRead
import PoolStage
open Lean
run_cmd
  let env ← getEnv
  let mut count := 0
  for (name,_) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if [`PoolRead,`PoolStage].contains env.header.moduleNames[idx]! then
        let axioms ← collectAxioms name
        unless axioms.all ([`propext,`Quot.sound,`Classical.choice].contains ·) do
          throwError "unexpected axioms for {name}: {axioms}"
        count := count+1
  logInfo m!"{count} owned declarations inspected"
