import Public
import Identity
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules := #[`Every,`Lengths,`Grows,`Obstruction,`Cardinal,`Trial,`Identity,`Public]
  let roots : Array Name := #[]
  let mut tally : Std.HashMap Name Nat := {}
  for (name,_) in env.constants do
    let some i := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[i.toNat]!
    let family := if modules.contains module then some module else roots.find? (·.isPrefixOf name)
    let some owner := family | continue
    let axs ← collectAxioms name
    unless axs.all (fun a => #[`propext,`Classical.choice,`Quot.sound].contains a) do throwError m!"{name}: {axs}"
    tally := tally.insert owner (1+tally.getD owner 0)
  for owner in modules ++ roots do
    let c := tally.getD owner 0
    unless c > 0 do throwError m!"missing {owner}"
    logInfo m!"{owner} {c}"
