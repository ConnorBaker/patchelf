import CleanBacking
open Patchelf Elf CleanValidity

def CleanValidity.backingControl (path : String) : IO Unit := do
  let src ← IO.FS.readBinFile path
  let old ← IO.ofExcept ((parse src).mapError reprStr)
  let out ← IO.ofExcept (CLI.moveOrdinaryPool src old.elf "$ORIGIN/../lib".toUTF8)
  let some pi := old.elf.dynstrIdx | throw (IO.userError "no pool")
  let firstSize := 64 + 32
  let x := out[firstSize]!
  let trimmed := out.set! firstSize (x-1)
  for (s,b) in [("moved",out),("one byte short",trimmed)] do
    let e ← IO.ofExcept ((parse b).mapError reprStr)
    IO.println s!"{s}, size-low={b[firstSize]!}, backing={repr ((loads old.elf e.elf pi).map (fun _ => true))}, wire={repr (validateImageSections b e.elf)}"
