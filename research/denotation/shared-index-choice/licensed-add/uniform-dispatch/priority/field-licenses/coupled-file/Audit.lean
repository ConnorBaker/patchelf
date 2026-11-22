import Joined
import Patchelf.Main
import Lean

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut count := 0
  for (n,_) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[i]!
    if owner ∈ [`ActualStage,`Stage,`OldAreas,`CoupledFile,`Origin,`Joined,
      `PrefixOriginal,`FromOriginal,`File,`TypedFile,`PrefixPublication] then
      let axioms ← Lean.collectAxioms n
      unless axioms.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
        throwError m!"{n}: {axioms}"
      count := count+1
  logInfo m!"checked {count} declarations in the eleven added or modified caller modules"
