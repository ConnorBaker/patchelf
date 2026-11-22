import AppendExtent
import PathCapacity
import Lean
open Lean Elab Command
run_elab do
  let e ← getEnv
  let mut c := 0
  for (n,_) in e.constants.toList do
    let some i := e.getModuleIdxFor? n | continue
    if [`AppendExtent, `WireExtent, `PathCapacity, `Extent, `PathPoolAdmission].contains e.header.moduleNames[i]! then
      let axioms ← Lean.collectAxioms n
      unless axioms.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do throwError m!"{n} {axioms}"
      c := c+1
  logInfo m!"standard {c}"
