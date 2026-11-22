import ReaderEquivalence
import Joined
import Lean
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut count := 0
  for (n,_) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    if env.header.moduleNames[i]! ∈ [`Patchelf.Elf.PathSymbolNames,`Acquire,`StageFresh,`ReaderEquivalence] then
      let xs ← Lean.collectAxioms n
      unless xs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do throwError m!"{n}: {xs}"
      count := count+1
  logInfo m!"checked {count} declarations in the four changed or migration modules"
