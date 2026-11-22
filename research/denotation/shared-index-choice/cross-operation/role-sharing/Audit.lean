import Lean
import Joined
import ReaderEquivalence
import IndexedEquivalence
open Lean
run_elab do
  let env ← getEnv
  let mut count := 0
  let mut proofs := 0
  for (name, decl) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if mod == `Patchelf.Elf.PathSymbolNames || (!mod.toString.contains '.' && mod != `Lean && mod != `Init) then
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then
        throwError "unexpected declaration {name} {axioms}"
      count := count+1
      if decl matches .thmInfo _ then proofs := proofs+1
  logInfo m!"verified {count} declarations and {proofs} theorems"
