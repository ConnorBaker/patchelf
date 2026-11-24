import Audit
import Lean

open Lean in
run_meta do
  let env ← getEnv
  let modules := [`AbiFile, `ClearFile, `Compound, `FirstPath, `FlagFile, `NixFixup,
    `OneInput, `Public, `Published, `SourceFile]
  let mut count := 0
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless modules.contains env.header.moduleNames[index.toNat]! do continue
    let axioms ← collectAxioms name
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
      throwError "{name} uses {axioms}"
    if info matches .thmInfo _ then
      if info.isUnsafe then throwError "unsafe proof in {name}"
    count := count + 1
  IO.println s!"audited {count} declarations from the ten proof modules"
