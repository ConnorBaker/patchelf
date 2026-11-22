import Lean
import OriginalTail
open Lean
run_elab do
  let env ← getEnv
  let mut total := 0
  let mut theorems := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if [`EmittedByte, `TailFrame, `TailRepair, `OriginalTail, `HeaderEnroll, `Headers, `StableView, `Frame, `LoadTail, `Point].contains env.header.moduleNames[idx.toNat]! then
      let axioms ← collectAxioms name
      if info.isUnsafe || axioms.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then
        throwError "unexpected declaration {name} {axioms}"
      total := total + 1
      if info matches .thmInfo _ then theorems := theorems + 1
  unless total > 0 && theorems > 0 do throwError "empty audit"
  logInfo m!"owned {total}, theorems {theorems}, standard axioms"
