import OrdinaryRetained
import Lean

open Lean Elab Command
run_elab do
  let env ← getEnv
  let mut counts : Std.HashMap Name Nat := {}
  for (decl,_) in env.constants.toList do
    let some ix := env.getModuleIdxFor? decl | continue
    let owner := env.header.moduleNames[ix.toNat]!
    if owner == `Init || owner == `Lean || owner.getRoot == `Lean ||
        owner.getRoot == `Init || owner.getRoot == `Std ||
        owner.getRoot == `Patchelf || owner.getRoot == `Cli then continue
    let axioms ← Lean.collectAxioms decl
    let bad := axioms.filter fun n => n != ``propext && n != ``Classical.choice && n != ``Quot.sound
    unless bad.isEmpty do throwError "unexpected axioms {decl} {bad}"
    counts := counts.insert owner ((counts[owner]?).getD 0 + 1)
  for (owner,count) in counts.toList.mergeSort (fun a b => a.1.toString < b.1.toString) do
    logInfo m!"owned {owner} {count}"
