import PackageSequenceMain
import Lean
open Lean Elab Command
run_cmd do
  for n in (← getEnv).header.moduleNames do
    logInfo m!"MODULE {n}"
