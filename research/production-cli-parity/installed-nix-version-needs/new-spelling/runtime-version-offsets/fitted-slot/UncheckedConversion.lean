import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [name,outName] := args | throw (IO.userError "source, output")
  let src ← IO.FS.readBinFile name
  let parsed ← IO.ofExcept ((parse src).mapError reprStr)
  let some source ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no roles")
  let text := "$ORIGIN/providers".toUTF8
  let .bytes out ← IO.ofExcept ((replaceMultiplePathsBytes { forceRpath := true } src parsed.elf text).mapError (·.message)) | throw (IO.userError "no bytes")
  IO.FS.writeBinFile outName out
  IO.println <| match PathOccurrences.check src source text true out with
    | .ok _ => "checked" | .error e => e
