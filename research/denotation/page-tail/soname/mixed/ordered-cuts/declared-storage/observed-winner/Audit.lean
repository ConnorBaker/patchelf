import Lean
import ObservedMain
import PublicMain
import ChoiceValidity
import ClassPublic
open Lean
run_elab do
  let env ← getEnv
  let mut count := 0
  let mut proofs := 0
  for (name, decl) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[index.toNat]!
    unless moduleName == `Init || moduleName == `Lean || moduleName.toString.contains '.' do
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun ax => ![`propext,`Classical.choice,`Quot.sound].contains ax) then
        throwError "unexpected declaration {name} {axioms}"
      count := count+1
      if decl matches .thmInfo _ then proofs := proofs+1
  logInfo m!"owned {count}, theorems {proofs}, standard axioms"
