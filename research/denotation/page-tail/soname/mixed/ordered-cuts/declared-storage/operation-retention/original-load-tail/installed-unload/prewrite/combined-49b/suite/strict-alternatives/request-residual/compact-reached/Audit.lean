import Lean
import Original
open Lean Elab Command
run_cmd
  let env ← getEnv
  let mut count := 0
  for (name,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `Original do continue
    for ax in ← Lean.collectAxioms name do
      unless [`propext,`Quot.sound,`Classical.choice].contains ax do throwError "unexpected axiom {ax} in {name}"
    count := count+1
  IO.println s!"audited {count} declarations"
