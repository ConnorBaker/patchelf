import Lean
import CutReadback
import CutControls
import ForecastCut
open Lean
run_elab do
  let env ← getEnv
  let owned := [`CutReadback,`CutWire,`DynamicValidity,`CutRows,`EditRows,`PoolEdit,`CutLayout,`CutValidity,`VerifiedCut,`ForecastCut,`CutControls]
  let mut seen := #[]
  let mut count := 0
  let mut proofs := 0
  for (name,decl) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[index.toNat]!
    if owned.contains moduleName then
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun ax => ![`propext,`Classical.choice,`Quot.sound].contains ax) then
        throwError "unexpected declaration {name} {axioms}"
      unless seen.contains moduleName do seen := seen.push moduleName
      count := count+1
      if decl matches .thmInfo _ then proofs := proofs+1
  unless seen.size==owned.length do throwError "missing an owned module"
  logInfo m!"{seen.size} owned modules, {count} declarations, {proofs} theorems, standard axioms"
