import Lean
import SymbolShape

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for mod in [`RoleElection, `SymbolShape] do
    let some idx := env.getModuleIdx? mod | throwError "missing {mod}"
    let mut checked := 0
    for (decl, info) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        if info.isUnsafe then throwError "unsafe {decl}"
        for axiomName in ← collectAxioms decl do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
            throwError "unexpected {axiomName} at {decl}"
        checked := checked + 1
    unless checked > 0 do throwError "empty {mod}"
    logInfo m!"{mod} {checked} checked"
