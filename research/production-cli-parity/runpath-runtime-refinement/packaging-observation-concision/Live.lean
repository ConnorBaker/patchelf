import Lean
import Lean.Util.FoldConsts
import PackagingAppendMain
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modOf := fun (n : Name) => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let mut queue := [`main,`ElfDenotation.PackagingAppend.usefulFor,`ElfDenotation.PackagingAppend.useful,`ElfDenotation.PackagingAppend.useful_runtime,`ElfDenotation.PackagingAppend.runFor,`ElfDenotation.PackagingAppend.Result,`ElfDenotation.PackagingAppend.Useful]
  let mut seen : NameHashSet := {}
  let f ← IO.FS.Handle.mk (← IO.getEnv "ELF_LIVE_EDGES").get! .write
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    let some mod := modOf n | continue
    for dep in c.getUsedConstantsAsSet do
      let some other := modOf dep | continue
      if other.getNumParts != 1 || [`Lean,`Init,`Std,`Mathlib,`Batteries].contains other then continue
      f.putStrLn s!"{mod}\t{n}\t{other}\t{dep}"
      queue := dep :: queue
  f.flush
