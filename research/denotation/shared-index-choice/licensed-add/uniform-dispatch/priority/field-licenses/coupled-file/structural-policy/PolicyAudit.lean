import StructuralPolicy
import Lean

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut count := 0
  for (name,_) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[index]! ∈ [`RoleShape,`PolicyPlacement,`PolicyAlgebra,`StructuralPolicy] then
      let uses ← Lean.collectAxioms name
      unless uses.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do throwError m!"{name} {uses}"
      count := count+1
  logInfo m!"audited {count} structural declarations"
