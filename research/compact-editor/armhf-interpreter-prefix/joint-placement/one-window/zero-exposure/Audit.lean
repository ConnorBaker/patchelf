import Covered
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name,decl) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    unless [`Editor.Header,`Projection,`Installed,`Scheduled,`Covered].contains env.header.moduleNames[i]! do continue
    if decl.isUnsafe || (← collectAxioms name).any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then
      throwError "unexpected declaration {name}"
    count := count+1
  if count == 0 then throwError "empty audit"
  logInfo m!"{count} declarations checked"
