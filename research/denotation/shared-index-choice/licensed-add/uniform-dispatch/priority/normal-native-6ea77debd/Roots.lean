import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def main (args : List String) : IO Unit := do
  for pair in args do
    let [src,out] := pair.splitOn "=" | throw (IO.userError "expected original=output")
    let a ← IO.FS.readBinFile src
    let b ← IO.FS.readBinFile out
    let areas ← IO.ofExcept (BootstrapPrefix.oldAreas a)
    let before ← IO.ofExcept (BootstrapPrefix.observed a areas)
    let after ← IO.ofExcept (BootstrapPrefix.observed b areas)
    let mut same := #[]
    for ((p,worlds),(q,news)) in before.zip after do
      for ((origin,reads),(next,updated)) in worlds.zip news do
        same := same.push (p,q,origin,next,(reads.zip updated).map (fun (old,new) => old == new))
    IO.println (repr (pair,areas.map (fun s => (s.pos,s.len)),before == after,same,
      (← IO.ofExcept (BootstrapPrefix.routing a)) == (← IO.ofExcept (BootstrapPrefix.routing b)),
      (retainRuntimeRelocations a b).isOk))
