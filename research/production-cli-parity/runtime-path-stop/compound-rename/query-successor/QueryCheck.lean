import Patchelf.CLI.RenameQueries
open Patchelf Patchelf.CLI Patchelf.Elf
def main (args : List String) : IO UInt32 := do
  let [input,output] := args | return 2
  let src ← IO.FS.readBinFile input
  let out ← IO.FS.readBinFile output
  let e ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let planned ← IO.ofExcept ((renamedSymbols e.elf [("stub","changed")]).mapError CliError.message)
  match checkRenameQueries src out e.elf planned [("stub","changed")] with
  | .ok () => IO.println "accepted"; return 0
  | .error why => IO.println why; return 1
