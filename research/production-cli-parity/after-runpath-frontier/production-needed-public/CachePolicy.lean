import Patchelf.CLI.Flags

open Patchelf.Elf

def main (args : List String) : IO Unit := do
  let [file, oldFile, newFile] := args | throw (IO.userError "expected input, old name, and new name files")
  let src ← IO.FS.readBinFile file
  let e ← IO.ofExcept ((parse src).mapError reprStr)
  let old ← IO.FS.readBinFile oldFile
  let new ← IO.FS.readBinFile newFile
  let request ← IO.ofExcept (NeededReplacement.request src e.elf [(old, new)])
  IO.println (request.map (·.invalidate))
