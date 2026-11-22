import Patchelf.Elf.PathVersionNeeds
open Patchelf Elf ClassView
def comparePair (src out : ByteArray) := do
  let some s ← pathNameSource src | throw "no source"
  let some t ← pathNameSource out | throw "no target"
  PathVersionNeeds.check src s out t
def main (args : List String) : IO Unit := do
  let src :: files := args | throw (IO.userError "source and proposals")
  let b ← IO.FS.readBinFile src
  for f in files do IO.println s!"{f}: {repr (comparePair b (← IO.FS.readBinFile f))}"
