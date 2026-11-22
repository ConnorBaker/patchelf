import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [x,y,text] := args | return
  let src ← IO.FS.readBinFile x
  let dst ← IO.FS.readBinFile y
  let e ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let some s ← IO.ofExcept (pathNameSource src) | return
  let some t ← IO.ofExcept (pathNameSource dst) | return
  let old ← IO.ofExcept (definedPoolReads src s)
  let proposal ← IO.ofExcept (definedPoolReads dst t)
  let clean ← IO.ofExcept (MappedPathSet.cleanup src s dst proposal.2 true true)
  let restored := restorePoolReaders src e.elf clean
  IO.println (repr (pathProgramReads src e.elf |>.size, old.1.retained proposal.1,clean == dst,
    restored.map (· == dst)))
  IO.println (repr ((moveOrdinaryPoolUsing src e.elf text.toUTF8 (fun _ => pure dst) true true).map (·.size)))
