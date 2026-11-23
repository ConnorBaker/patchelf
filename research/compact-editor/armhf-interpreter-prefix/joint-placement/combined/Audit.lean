import Main
import Lean
open Lean
run_elab do
  let env ← getEnv
  let mut count := 0
  for (name,decl) in env.constants.toList do
    let n := privateToUserName name
    unless [`CommandLaw,`Editor.Dynamic.EOFPool.finish,`Editor.Dynamic.EOFPool.checked,
      `Editor.Dynamic.snoc_write,`Editor.Interpreter.afterAllocation].any (·.isPrefixOf n) do continue
    let axioms ← collectAxioms name
    if decl.isUnsafe || axioms.any (![`propext,`Quot.sound,`Classical.choice].contains ·) then
      throwError "unexpected declaration {name} {axioms}"
    count := count+1
  if count < 45 then throwError "incomplete declaration audit {count}"
  logInfo m!"{count} command and joining declarations checked"
