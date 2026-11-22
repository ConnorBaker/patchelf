import Patchelf.Main
import LoadLicense
import Lean

open Lean Elab Command in
run_elab do
  let e ← getEnv
  let mut count := 0
  for (n, _) in e.constants.toList do
    let some i := e.getModuleIdxFor? n | continue
    if e.header.moduleNames[i]! ∈ [`Patchelf.Elf.BootstrapPrefix, `Patchelf.CLI.Flags, `Patchelf.Main, `FixedWindows, `LoadLicense] then
      let as ← Lean.collectAxioms n
      unless as.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
        throwError m!"{n}: {as}"
      count := count + 1
  logInfo m!"checked {count} declarations"

