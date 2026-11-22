import Lean
import Original
open Lean
run_elab do
  let env ← getEnv
  for mod in [`PoolWords,`Construction,`UsefulImage,`Original] do
    let mut counts := (0,0)
    for (name, decl) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      if env.header.moduleNames[idx.toNat]! != mod then continue
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then
        throwError "unexpected declaration {name} {axioms}"
      counts := (counts.1 + 1, counts.2 + if decl matches .thmInfo _ then 1 else 0)
    if counts.1 == 0 then throwError "missing module {mod}"
    logInfo m!"{mod} {counts.1} declarations, {counts.2} theorems"
