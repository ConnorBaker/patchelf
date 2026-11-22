import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [x,y,text] := args | return
  let b ← IO.FS.readBinFile x
  let t ← IO.FS.readBinFile y
  let e ← IO.ofExcept ((parse b).mapError parseErrorMessage)
  let alternative := moveOrdinaryPoolUsing b e.elf text.toUTF8 (fun _ => pure t) true true
  IO.println (repr (alternative.map (·.size)))
