import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [left,right,expected] := args | throw (IO.userError "LEFT RIGHT SAME")
  let a ← IO.FS.readBinFile left
  let b ← IO.FS.readBinFile right
  let old ← IO.ofExcept (pathNameRoles a)
  let new ← IO.ofExcept (pathNameRoles b)
  let same := old == new
  IO.println s!"same_registered_names_and_dynamic_strings={same}"
  unless old.isSome && new.isSome && same == (expected == "true") do
    throw (IO.userError "unexpected observation")
