import Direct
import Bridge
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules := #[`Attach,`Direct,`Once,`Bridge]
  let mut tally : Std.HashMap Name Nat := {}
  for (name,_) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[idx.toNat]!
    unless modules.contains module do continue
    let axs ← collectAxioms name
    unless axs.all (fun a => #[`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError m!"{name}: {axs}"
    tally := tally.insert module (1 + tally.getD module 0)
  for module in modules do
    let count := tally.getD module 0
    unless count > 0 do throwError m!"missing {module}"
    logInfo m!"{module} {count}"
