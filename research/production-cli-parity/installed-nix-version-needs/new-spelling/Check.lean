import Patchelf.CLI.PathOccurrences
open Patchelf.Elf.ClassView Patchelf.CLI
def main (argv : List String) : IO Unit := do
  let [s,t,r] := argv | throw (IO.userError "source target requested")
  let original ← IO.FS.readBinFile s
  let target ← IO.FS.readBinFile t
  let some elected ← IO.ofExcept (pathNameSource original) | throw (IO.userError "no source view")
  let _ ← IO.ofExcept (PathOccurrences.check original elected r.toUTF8 false target)
  IO.println "accepted"
