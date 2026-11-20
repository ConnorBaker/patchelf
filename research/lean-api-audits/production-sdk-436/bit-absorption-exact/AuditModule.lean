import Patchelf.Elf.Ops.NoDefaultLib
import Lean
open Lean Elab Command
run_elab do
  let env ← getEnv
  let some own := env.getModuleIdx? `Patchelf.Elf.Ops.NoDefaultLib
    | throwError "missing actual imported module"
  for mod in env.header.moduleNames do
    if mod.toString.startsWith "Patchelf" then logInfo m!"imported-project {mod}"
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if env.getModuleIdxFor? name == some own then
      let axioms ← Lean.collectAxioms name
      let bad := axioms.filter fun n => n != ``propext && n != ``Classical.choice && n != ``Quot.sound
      unless bad.isEmpty do
        throwError "nonstandard axiom dependencies: {name}: {bad}"
      logInfo m!"owned {name}: {axioms}"
      count := count + 1
  logInfo m!"ALL-MODULE standard-axiom PASS: {count} declarations"
