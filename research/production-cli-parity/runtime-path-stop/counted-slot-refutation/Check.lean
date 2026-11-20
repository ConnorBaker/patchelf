import Patchelf.CLI.PathOccurrences
open Patchelf.Elf.ClassView

def main (args : List String) : IO UInt32 := do
  let [original, operand, emitted] := args | return 2
  let src ← IO.FS.readBinFile original
  let raw ← IO.FS.readBinFile operand
  let out ← IO.FS.readBinFile emitted
  let result := do
    let some roles ← pathNameSource src | throw "missing source roles"
    let _ ← Patchelf.CLI.PathOccurrences.check src roles raw false out
    pure ()
  match result with
  | .ok () => return 0
  | .error message => IO.eprintln message; return 1
