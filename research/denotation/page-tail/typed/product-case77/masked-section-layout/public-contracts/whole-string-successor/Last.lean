import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
private def describe (r : Except String ByteArray) :=
  match r with | .ok _ => "ok" | .error why => why
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let some s ← IO.ofExcept (pathNameSource b) | throw (IO.userError "no enrolled roles")
    let raw := "/original/long".toUTF8
    for (condition,proposed) in [("same", b),("empty",ByteArray.empty)] do
      let former := MappedPathSet.check b s raw true proposed
      let active := PathOccurrences.check b s raw true proposed
      IO.println s!"{(System.FilePath.mk file).fileName.getD file} {condition} multiple={PathOccurrences.multiple s} old={describe former} new={describe active}"
