import Lean
import Placed

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name,decl) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    unless [`Projection,`Placed].contains env.header.moduleNames[i]! ||
        [`Editor.Interpreter.changed_equal_width,`Editor.Interpreter.reads_at,`Editor.Interpreter.insert_reads,
         `Editor.Header.tableUsing,`Editor.Section.siteUsing,`Editor.Section.rowsUsing].contains name do continue
    if decl.isUnsafe || (← collectAxioms name).any (fun a => ![`propext,`Quot.sound,`Classical.choice].contains a) then
      throwError "unexpected declaration {name}"
    count := count + 1
  if count < 7 then throwError "incomplete audit"
  logInfo m!"{count} declarations verified"
