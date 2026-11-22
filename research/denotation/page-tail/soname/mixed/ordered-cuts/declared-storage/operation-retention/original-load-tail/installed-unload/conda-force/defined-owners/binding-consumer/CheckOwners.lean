import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView
def inspectPair (src out : ByteArray) := do
  let some s ← pathNameSource src | throw "no source"
  let some t ← pathNameSource out | throw "no target"
  return (PathVersionNeeds.check src s out t, MappedPathSet.retainChanged src out)
def main (args : List String) : IO Unit := do
  let src::files := args | throw (IO.userError "expected source and candidates")
  let b ← IO.FS.readBinFile src
  for f in files do
    IO.println s!"{f} {repr (inspectPair b (← IO.FS.readBinFile f))}"
