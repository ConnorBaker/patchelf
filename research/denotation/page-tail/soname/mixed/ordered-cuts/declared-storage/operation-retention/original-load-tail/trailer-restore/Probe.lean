import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [original,dest] := args | throw (IO.userError "original dest")
  let b ← IO.FS.readBinFile original
  let e := (← IO.ofExcept ((parse b).mapError reprStr)).elf
  let some s ← IO.ofExcept (pathNameSource b) | throw (IO.userError "missing source")
  let a ← IO.ofExcept ((neededAddition e ["$ORIGIN/../lib/long-directory-name".toUTF8]).mapError CliError.message)
  IO.FS.writeBinFile dest (← IO.ofExcept (advanceNeededPool {} b e a s))
