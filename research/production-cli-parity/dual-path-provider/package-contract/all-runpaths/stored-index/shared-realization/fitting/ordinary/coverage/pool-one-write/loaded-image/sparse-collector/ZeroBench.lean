import Patchelf.Elf.ClassObjects
open Patchelf Elf ClassView

def main (args : List String) : IO Unit := do
  let bytes ← IO.FS.readBinFile args[0]!
  let v ← IO.ofExcept (view bytes)
  let layer := fun a n => LoadPages.mk ⟨0,0⟩ 0 ⟨a,n⟩ true false
  let cuts := (List.range 32).map fun j => layer (j*4096) 4096
  for (label,ls) in [("whole",cuts++[layer 0 (32*4096)]),("split",cuts)] do
    let begin ← IO.monoNanosNow
    let mut successes := 0
    for i in [:100] do
      let start := i%2
      if (objectPayload v bytes ls ⟨start,32*4096-start⟩).isOk then successes := successes+1
    IO.println s!"{label} {successes} {((← IO.monoNanosNow)-begin)/100} ns/call"
