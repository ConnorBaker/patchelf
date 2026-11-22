import Lean
import CachePublication
import Acquisition
import ComparedReaders
open Lean
run_elab do
  let env ← getEnv
  let mut count := 0
  for (name, decl) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[i.toNat]!
    if [`Patchelf.Elf.ClassObjects,`Patchelf.Elf.PackageObjectReads,`ObjectReads,`ErasedObjects,
        `ObjectReadFrame,`CacheNotes,`Select,`Acquisition,`ComparedReaders].contains moduleName then
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun a => ![`propext,`Quot.sound,`Classical.choice].contains a) then
        throwError "unexpected declaration {name} {axioms}"
      count := count+1
  logInfo m!"{count} declarations"
