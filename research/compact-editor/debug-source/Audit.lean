import Lean
import Editor.DynamicPrefixProof
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`Editor.DynamicPrefixProof]
  let mut count := 0
  for (decl,_) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? decl | continue
    if modules.contains env.header.moduleNames[idx]! then
      let ax ← collectAxioms decl
      if ax.any (fun n => ![`propext,`Quot.sound,`Classical.choice].contains n) then
        throwError "unexpected axiom for {decl}: {ax}"
      count := count + 1
  if count == 0 then throwError "empty declaration audit"
  logInfo m!"{count} declarations verified"
