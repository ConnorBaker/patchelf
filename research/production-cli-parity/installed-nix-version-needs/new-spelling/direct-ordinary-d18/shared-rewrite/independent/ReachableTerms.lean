import ValidatorComparison
import Lean
open Lean in
run_cmd do
  let env ← getEnv
  let subset := ((← IO.getEnv "ELF_CHANGED_MODULES").getD "").splitOn ","
  let mut work := [`Patchelf.Research.FittingCommand.previousRun]
  let mut visited : Std.HashSet Name := {}
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    if visited.contains n then continue
    visited := visited.insert n
    let some mi := env.getModuleIdxFor? n | continue
    let name := env.header.moduleNames[mi.toNat]!
    if !subset.contains name.toString then continue
    let some c := env.find? n | throwError "missing {n}"
    let refs := c.getUsedConstantsAsSet.toList
    IO.println s!"{n}\t{name}\t{hash c.type}\t{c.value?.map hash}\t{String.intercalate " " ((refs.map toString).mergeSort (· < ·))}"
    work := refs ++ work
