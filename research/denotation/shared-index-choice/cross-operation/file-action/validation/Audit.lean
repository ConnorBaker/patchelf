import Lean
import WordSource
open Lean
run_elab do
  let env ← getEnv
  let mut count := 0
  for (name, decl) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if [`WordSource,`WordImage,`NeededWord,`DynamicValidity,`ModeImage,`NativeHeaderFrame,`DecodedFrame,`Coverage,`ExtractAt,`ProjectedSpellingPool].contains mod then
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then
        throwError "unexpected declaration {name} {axioms}"
      count := count + 1
  logInfo m!"{count} declarations"
