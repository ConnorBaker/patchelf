import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [name,dst] := args | throw (IO.userError "two files required")
  let src ← IO.FS.readBinFile name
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let raw := "$ORIGIN/../lib".toUTF8
  let out ← IO.ofExcept (moveOrdinaryPool src pe.elf raw <|> moveOrdinaryPool src pe.elf raw true)
  IO.FS.writeBinFile dst out
