import Lean
import Joint
import Migration
import Published
open Lean
run_elab do
  let env ← getEnv
  let mut counts := (0,0)
  for (name, decl) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if [`Patchelf.Elf.StoredNeeded,`Patchelf.Elf.NeededReplacement,`Joint,`Migration,`Published].contains mod then
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then
        throwError "unexpected declaration {name} {axioms}"
      counts := (counts.1 + 1, counts.2 + if decl matches .thmInfo _ then 1 else 0)
  logInfo m!"{counts.1} declarations, {counts.2} theorems"
