import FirstCandidate
import StoredOriginal
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules := #[`StoredEvidence,`StoredPolicy,`PublicationProjection,`FirstCandidate]
  let roots := #[`Patchelf.Elf.ClassView.MappedPathSet.acceptElected,`Patchelf.Elf.ClassView.MappedPathSet.checkElected,
    `Patchelf.Elf.ClassView.MappedPathSet.Checked,`Patchelf.Elf.ClassView.MappedPathSet.checkedCandidate,
    `Patchelf.Elf.ClassView.MappedPathSet.check,`Patchelf.Elf.ClassView.MappedPathSet.finishChecked,
    `Patchelf.Elf.ClassView.MappedPathSet.finish,`Patchelf.Elf.ClassView.MappedPathSet.chooseChanged,
    `Patchelf.Elf.ClassView.MappedPathSet.chooseSet,`Patchelf.CLI.storedMode?]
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
