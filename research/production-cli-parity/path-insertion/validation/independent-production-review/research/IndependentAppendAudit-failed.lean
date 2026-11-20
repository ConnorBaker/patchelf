import Lean
import RetainedAtResult
import CertifiedWitness
import OwnersMain
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules := [`RetainedAtResult,`CertifiedWitness,`OwnersMain]
  let mut counts : Array (Name × Nat) := #[]
  for mod in modules do
    let some _ := env.getModuleIdx? mod | throwError "missing {mod}"
    counts := counts.push (mod,0)
  for (decl, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      let mod := env.header.moduleNames[idx.toNat]!
      if modules.contains mod then
        let axioms ← collectAxioms decl
        unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
          throwError "{decl} uses {axioms}"
        counts := counts.map (fun (n,k) => (n,if n == mod then k+1 else k))
  for (mod,n) in counts do
    unless n > 0 do throwError "empty {mod}"
    logInfo m!"OWNED {mod} {n}"
