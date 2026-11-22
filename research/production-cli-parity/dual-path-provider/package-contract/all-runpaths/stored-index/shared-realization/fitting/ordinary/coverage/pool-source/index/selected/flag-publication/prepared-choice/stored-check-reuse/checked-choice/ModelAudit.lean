import ShorterLaws
import Policy
import Lean.Util.CollectAxioms
#print axioms Certified.elected_eq
#print axioms Certified.rights
#print axioms Certified.read_checked
#print axioms Certified.checked_eq
#print axioms Certified.chooser_eq
#print axioms Certified.finish_eq
#print axioms Certified.actual_eq
#print axioms CertifiedPolicy.equations
#print axioms Shorter.complete
#print axioms Shorter.publicChooser

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let owned := #[`Certified,`Observed,`ChoiceLaws,`Stored,`Policy,`GateLaws,`Shorter,`ShorterLaws]
  let mut counts : Std.HashMap Name Nat := {}
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless owned.contains mod do continue
    let axioms ← collectAxioms name
    unless axioms.all (fun x => #[`propext,`Classical.choice,`Quot.sound].contains x) do
      throwError m!"{name}: {axioms}"
    counts := counts.insert mod (counts.getD mod 0 + 1)
  for mod in owned do
    unless counts.contains mod do throwError m!"missing {mod}"
    logInfo m!"{mod} {counts.getD mod 0}"
