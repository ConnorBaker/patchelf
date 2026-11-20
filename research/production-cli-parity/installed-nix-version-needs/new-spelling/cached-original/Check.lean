import Patchelf.CLI.Flags

open Patchelf.Elf.ClassView Patchelf.CLI

def main (args : List String) : IO Unit := do
  let [source, request, output] := args | throw (IO.userError "source request-file emitted-file")
  let src ← IO.FS.readBinFile source
  let raw ← IO.FS.readBinFile request
  let dst ← IO.FS.readBinFile output
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source has no path roles")
  for (label, file) in [("original objects", src), ("emitted objects", dst)] do
    IO.println (label ++ " " ++ (match MappedPathSet.initialObjects file with
      | .ok _ => "read" | .error msg => msg))
  IO.println <| match PathOccurrences.check src roles raw false dst with
    | .ok _ => "checked"
    | .error msg => msg
