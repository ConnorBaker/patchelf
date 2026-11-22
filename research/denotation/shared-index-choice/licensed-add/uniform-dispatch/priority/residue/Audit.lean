import ResiduePlacement
import Lean

open Lean Elab Command in
run_elab do
  let e ← getEnv
  let mut count := 0
  for (n, _) in e.constants.toList do
    let some i := e.getModuleIdxFor? n | continue
    if e.header.moduleNames[i]! == `ResiduePlacement then
      let as ← Lean.collectAxioms n
      unless as.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
        throwError m!"{n}: {as}"
      count := count + 1
  logInfo m!"checked {count} declarations"

#guard ResiduePlacement.last? 191 (Fin.ofNat 256 192) == none
#guard ResiduePlacement.last? 192 (Fin.ofNat 256 192) == some 192
#guard ResiduePlacement.last? 511 (Fin.ofNat 256 448) == some 448
#guard ResiduePlacement.last? 0 (Fin.ofNat 1 93) == some 0
#guard ResiduePlacement.last? 0xfc78 (Fin.ofNat 65536 0xfec0) == none
