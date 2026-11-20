import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  for file in args do
    let bs ← IO.FS.readBinFile file
    let v ← IO.ofExcept (view bs)
    let p := fun i => v.format.field bs v.format.program (v.phBase i)
    let worlds ← IO.ofExcept (phtWorlds v p .glibcOpened)
    let payloads ← IO.ofExcept (osPathPayloads bs)
    for (size,layers,roots) in worlds do
      let samples := [0x10012,0x1c321,0x1f123,0x1ff18].map fun va =>
        (pageOrigin layers ⟨va,1⟩).bind (fun pos => bs[pos]?)
      IO.println s!"{file} {size} pht={roots} bytes={repr samples} opaque={repr (payloads.map fun (k,b) => (k,b.toByteArray.data))}"
