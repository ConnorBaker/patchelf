import Patchelf.Elf.ClassObjects
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [before,after] := args | throw (IO.userError "need before after")
  let a ← IO.FS.readBinFile before
  let b ← IO.FS.readBinFile after
  let left := do objectContents (← view a) a
  let right := do objectContents (← view b) b
  IO.println s!"before={repr left}"
  IO.println s!"after={repr right}"
  IO.println s!"retained={repr (retainObjects a b)}"
