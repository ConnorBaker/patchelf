import Lean
import SpellingRoleEffect
open Lean

run_elab do
  let env ← getEnv
  let mut count := 0
  let owners := [`SpellingMapped,`SpellingRoleEffect,`SpellingRows,`SpellingSections]
  for (name, decl) in env.constants.toList do
    let some owner := env.getModuleIdxFor? name | continue
    unless owners.contains env.header.moduleNames[owner.toNat]! do continue
    let axioms ← collectAxioms name
    if decl.isUnsafe || axioms.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then
      throwError "unexpected declaration {name} {axioms}"
    count := count+1
  logInfo m!"{count} checked declarations"
