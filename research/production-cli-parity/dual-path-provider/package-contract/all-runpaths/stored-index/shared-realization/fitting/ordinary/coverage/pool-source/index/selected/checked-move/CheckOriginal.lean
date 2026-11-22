import OriginalChecked
import CheckPaths
import CheckSuccess
open Patchelf Elf ClassView MappedPathSet PoolSource Moved.Requested

def main (args : List String) : IO Unit := do
  if let "--complete" :: files := args then return ← completeCase files
  if let "--paths" :: files := args then return ← mutants files
  let src ← IO.FS.readBinFile args[0]!
  let raw := "$ORIGIN/../lib".toUTF8
  match fromOriginal src raw with
  | .error e => IO.println ("declined "++e)
  | .ok r =>
    let result ← IO.ofExcept (validation r.move.clean)
    IO.FS.writeBinFile args[1]! result
    IO.println s!"original-only through check and trailer; final parse/sections/cache passed, {result.size} bytes"
