import Lean
import Check
open Lean

run_elab do
  let env ← getEnv
  let mut count := 0
  let mut proofs := 0
  for (n,c) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    if [`Check,`StateWP,`ClassDecision,`ClassPublic].contains env.header.moduleNames[i.toNat]! then
      let axs ← collectAxioms n
      if c.isUnsafe || axs.any (fun ax => ![`propext,`Classical.choice,`Quot.sound].contains ax) then
        throwError "unexpected declaration {n} {axs}"
      count := count+1
      if c matches .thmInfo _ then proofs := proofs+1
  logInfo m!"Checked {count} declarations and {proofs} theorems"
