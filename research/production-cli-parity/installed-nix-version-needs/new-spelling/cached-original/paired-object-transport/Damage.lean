import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [start,stop,request] := args | return
  let src ← IO.FS.readBinFile start
  let out ← IO.FS.readBinFile stop
  let some source ← IO.ofExcept (pathNameSource src) | return
  let observed := PathOccurrences.check src source (← IO.FS.readBinFile request) false out
  match observed with
  | .error why => IO.println why
  | .ok _ => throw (IO.userError "accepted changed object")
