import Lean
import QualifyControls
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for mod in [`StringReads, `Occurrences, `PathStrings, `RewriteRange, `VerdefNames, `VerdefSlot, `RangeReads, `Dispatch, `Obsolete, `VerdefSelect, `SelectionResources, `UsefulCleanup, `QualifyVerdefSlot, `QualifyReadResources, `QualifySelection, `QualifiedCleanup, `QualifyControls] do
    let some idx := env.getModuleIdx? mod | throwError "module missing: {mod}"
    for (decl, _) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        logInfo m!"OWNED {mod} {decl}"
        elabCommand (← `(#print axioms $(mkIdent decl)))
