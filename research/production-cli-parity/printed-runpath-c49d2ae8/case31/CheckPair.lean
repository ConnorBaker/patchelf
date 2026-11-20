import Patchelf.CLI.PathOccurrences
open Patchelf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [source, target, request] := args | throw (IO.userError "expected source, target, request")
  let src ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile target
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
  let checked ← IO.ofExcept (CLI.PathOccurrences.check src s request.toUTF8 false out)
  if checked != out then throw (IO.userError "checker returned different bytes")
  IO.println "accepted"
