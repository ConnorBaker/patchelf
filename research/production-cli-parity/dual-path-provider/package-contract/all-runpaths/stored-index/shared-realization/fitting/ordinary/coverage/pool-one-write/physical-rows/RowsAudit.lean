import CasesPhysical
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (decl,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    if [`ScalarOnly,`ScalarWord,`PhysicalRows,`CasesPhysical].contains env.header.moduleNames[idx.toNat]! then
      let ax ← collectAxioms decl
      if ax.any (fun n => ![`propext,`Quot.sound,`Classical.choice].contains n) then throwError "{decl} {ax}"
      count := count+1
  logInfo m!"audited {count}"
