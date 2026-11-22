import Lean
import VisibleForce
import NormalCase
open Lean
run_elab do
  let env ← getEnv
  let mut total := 0
  let mut proofs := 0
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx.toNat]! != `Init && env.header.moduleNames[idx.toNat]! != `Lean && !(env.header.moduleNames[idx.toNat]!.toString.contains '.') then
      let ax ← collectAxioms name
      if info.isUnsafe || ax.any (fun n => ![`propext,`Classical.choice,`Quot.sound].contains n) then
        throwError "unexpected declaration {name} {ax}"
      total := total+1
      if info matches .thmInfo _ then proofs := proofs+1
  logInfo m!"owned {total}, theorems {proofs}, standard axioms"
