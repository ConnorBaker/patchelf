import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [file,count] := args | throw (IO.userError "input count")
  let n := count.toNat?.getD 0
  let src ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse src).mapError parseErrorMessage)).elf
  let a : FlagArgs := {values := [("--add-rpath",.inr "x".toUTF8)]}
  let some (.perRole roles arg named) := addPathRequest? a src e | throw (IO.userError "per-role")
  let start ← IO.monoMsNow
  for i in [:n] do
    let outcome := storedRoleAppend a {outputPath:=some ⟨toString i⟩} src e roles arg named
    if i==0 then IO.println (outcome.map ByteArray.size)
  IO.println ((← IO.monoMsNow)-start)
