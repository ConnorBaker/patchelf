import Patchelf
import SharedEmittedProgram
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for moduleName in #[`Patchelf.Elf.SharedProgramSchema,`SharedProgramCodec,`SharedSchemaLaw,`SharedEmittedProgram,`ActualEncodedPHT,`SyncLayout,
      `Patchelf.Elf.Encoder,`Patchelf.Elf.ByteRoundtrip] do
    let some module := env.getModuleIdx? moduleName | throwError "missing module {moduleName}"
    let mut count := 0
    for (name, _) in env.constants.toList do
      if env.getModuleIdxFor? name == some module then
        let axioms ← collectAxioms name
        unless axioms.all (fun a => #[`propext,`Classical.choice,`Quot.sound].contains a) do
          throwError "nonstandard axioms in {name}: {axioms}"
        count := count+1
    logInfo m!"all-owned {moduleName}: {count} standard"
