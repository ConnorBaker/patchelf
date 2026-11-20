import Patchelf
import Patchelf.Main
import Lean
open Lean Elab Command
run_elab do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "Patchelf." || name.toString.startsWith "_private.Patchelf." then
      let axioms ← Lean.collectAxioms name
      let bad := axioms.filter fun n => n != ``propext && n != ``Classical.choice && n != ``Quot.sound
      unless bad.isEmpty do
        logInfo m!"nonstandard axiom dependencies: {name}: {bad}"
      count := count + 1
  logInfo m!"axiom inventory complete: {count} project-owned declarations reachable through library and normal Main"
