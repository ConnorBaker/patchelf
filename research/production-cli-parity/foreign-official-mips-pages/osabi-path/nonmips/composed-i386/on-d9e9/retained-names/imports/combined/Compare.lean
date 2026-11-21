import Patchelf.CLI.Flags
open Patchelf.CLI

def main (args : List String) : IO Unit := do
  let [old,new,expected] := args | throw (IO.userError "expected two paths and expected equality")
  let a ← IO.ofExcept (i386Imports (← IO.FS.readBinFile old))
  let b ← IO.ofExcept (i386Imports (← IO.FS.readBinFile new))
  let actual := if a == b then "equal" else "changed"
  unless actual == expected do throw (IO.userError s!"expected {expected}, got {actual}")
  IO.println actual
