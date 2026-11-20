import Lean
import Patchelf.Elf.PathIndexAssignments
open Lean Elab Command
run_cmd do
 let env ← getEnv
 for n in env.header.moduleNames do IO.println s!"IMPORT\t{n}"
