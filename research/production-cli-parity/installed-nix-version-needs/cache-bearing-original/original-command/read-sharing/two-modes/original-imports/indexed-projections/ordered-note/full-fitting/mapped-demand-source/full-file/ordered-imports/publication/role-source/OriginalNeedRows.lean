import PresentRoles
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheFitImage.TwoMode MappedPathSet
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "input")
  let src ← IO.FS.readBinFile file
  let some before ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source roles")
  let rows := needRows before
  IO.println (supported before, bounded before, rows.all (fun w => w.2.all Array.isEmpty))
  IO.println (repr rows)
