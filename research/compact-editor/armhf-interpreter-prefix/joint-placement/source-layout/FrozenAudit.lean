import Lean
import Editor.Dynamic
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in [`Editor.Dynamic.frozenPlace,`Editor.Dynamic.frozen_place] do
    let some decl := env.find? name | throwError "missing {name}"
    let axioms ← collectAxioms name
    if decl.isUnsafe || axioms.any (fun a => ![`propext,`Quot.sound,`Classical.choice].contains a) then
      throwError "unexpected declaration {name}"
    logInfo m!"{name} {axioms}"
