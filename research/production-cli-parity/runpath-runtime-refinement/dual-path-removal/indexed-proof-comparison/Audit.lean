import Lean
import Indexed
import Patchelf.Elf.ClassRemovalStrings
#print axioms IndexedRemoval.selected_origin
#print axioms IndexedRemoval.selected_rows
open Lean Elab Command
run_cmd do
 let env ← getEnv
 for m in env.header.moduleNames do
  if m.getRoot == `Patchelf then IO.println s!"MODULE\t{m}"
