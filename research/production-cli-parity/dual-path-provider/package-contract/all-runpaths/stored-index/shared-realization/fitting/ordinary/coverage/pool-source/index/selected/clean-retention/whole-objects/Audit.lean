import Lean
import CheckJoined
open Lean Elab Command
run_elab do
  let env ← getEnv
  let mods := #[`Blocks,`Fragment,`Traverse,`EffectiveCell,`Algebra,`RawBridge,`ReadPiece,`Attains,`ByteFrame,`Cursor,`PageOrigin,`Dense,`FastOrigin,`Refines,`Actual,`DomainLaw,`RawDomain,`NominalTransport,`CleanInput,`CleanObject,`CleanRelocations,`ExactObjects,`CheckJoined]
  let mut counts := #[]
  for mod in mods do
    let found := env.getModuleIdx? mod
    let some idx := found | throwError "missing {mod}"
    let mut ct := 0
    for (name,_) in env.constants.toList do
      if env.getModuleIdxFor? name == some idx then
        let bad := (← Lean.collectAxioms name).filter fun a => ![``propext,``Classical.choice,``Quot.sound].contains a
        unless bad.isEmpty do throwError "nonstandard {name}: {bad}"
        ct := ct+1
    counts := counts.push (mod,ct)
  logInfo m!"standard axioms {counts}"
