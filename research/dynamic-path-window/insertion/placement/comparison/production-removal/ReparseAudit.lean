import Lean
import Selected
import ObservePublication
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for mod in [`Compact,`Bound,`Dispatch,`Reparse,`Restore,`Selected,`ObservePublication] do
    let some idx := env.getModuleIdx? mod | throwError "missing {mod}"
    let mut count := 0
    for (decl, _) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        let axioms ← collectAxioms decl
        unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
          throwError "{decl} uses {axioms}"
        count := count+1
    unless count > 0 do throwError "empty module {mod}"
    logInfo m!"{mod}: all {count} declarations checked"
