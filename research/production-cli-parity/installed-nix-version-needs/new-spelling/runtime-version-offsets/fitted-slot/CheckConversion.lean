import Patchelf.CLI.Flags
open Patchelf.Elf.ClassView Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "source output")
  let src ← IO.FS.readBinFile a
  let out ← IO.FS.readBinFile b
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source roles")
  IO.println <| match PathOccurrences.check src s "$ORIGIN/providers".toUTF8 true out with
    | .ok _ => "checked" | .error e => e
