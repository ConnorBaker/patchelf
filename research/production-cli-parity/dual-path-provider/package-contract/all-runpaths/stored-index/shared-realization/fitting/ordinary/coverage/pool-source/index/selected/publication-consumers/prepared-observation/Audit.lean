import Joined
import Information
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules := #[`Joins,`Values,`Law,`Outer,`CompactCommit,`Joined,`Information]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless modules.contains m do continue
    let axs ← collectAxioms n
    unless axs.all (fun a => #[`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError m!"{n} depends on {axs}"
    counts := counts.insert m ((counts.getD m 0)+1)
  for m in modules do
    let count := counts.getD m 0
    unless count > 0 do throwError m!"missing module {m}"
    logInfo m!"{m} {count}"
