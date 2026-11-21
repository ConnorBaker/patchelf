import RawDomain
import Enrolled
import Lean
open Lean Elab Command
run_elab do
  let env ← getEnv
  for owner in [`EffectiveCell,`DomainLaw,`RawBridge,`RawDomain,`Enrolled] do
    let some ix := env.getModuleIdx? owner | throwError "missing module {owner}"
    let mut count := 0
    for (name,_) in env.constants.toList do
      if env.getModuleIdxFor? name == some ix then
        let ax ← collectAxioms name
        unless ax.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
          throwError "unexpected axioms {name} {ax}"
        count := count + 1
    unless count > 0 do throwError "no declarations for {owner}"
    logInfo m!"owned {owner} {count} std3"
