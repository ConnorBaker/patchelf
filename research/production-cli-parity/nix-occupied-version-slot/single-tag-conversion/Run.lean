import Patchelf.CLI.PathRows
open Patchelf Patchelf.Elf Patchelf.CLI

def main (args : List String) : IO Unit := do
  match args with
  | [input, request, target] =>
    let bs ← IO.FS.readBinFile input
    let bytes ← IO.FS.readBinFile request
    let .ok pe := parse bs | throw (IO.userError "parse failed")
    let .ok (.bytes out) := replaceMultiplePathsBytes {forceRpath := true} bs pe.elf bytes
      | throw (IO.userError "path edit failed")
    IO.FS.writeBinFile target out
  | _ => throw (IO.userError "input request output")
