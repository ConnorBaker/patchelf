import TypedRuntimeRoles
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    if `ElfDenotation.TypedRelocations.RuntimeRoles |>.isPrefixOf n then
      logInfo m!"ACTUAL_DECL {n}"
