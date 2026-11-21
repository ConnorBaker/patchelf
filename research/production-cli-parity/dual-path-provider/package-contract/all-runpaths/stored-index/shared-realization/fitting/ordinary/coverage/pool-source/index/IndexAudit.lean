import Lean
import IndexCases
open Lean Elab Command
run_elab do
  let env ← getEnv
  let mods := [`Schedule,`Link,`Names,`Symbols,`Placed,`Observer,`World,`Source,
    `CountedPrefix,`IndexByte,`IndexSchedule,`IndexInput,`PrepFootprint,`AppendIndex,`IndexSource,`ScalarWord,`IndexScalar,`IndexCases]
  let mut counts := #[]
  for mod in mods do
    let some idx := env.getModuleIdx? mod | throwError "absent {mod}"
    let mut ct := 0
    for (n, _) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        let bad := (← Lean.collectAxioms n).filter fun a => ![``propext,``Classical.choice,``Quot.sound].contains a
        unless bad.isEmpty do throwError "nonstandard {n}: {bad}"
        ct := ct+1
    if ct==0 then throwError "no declarations owned by {mod}"
    counts := counts.push (mod,ct)
  logInfo m!"standard-axiom research declarations {counts}"
