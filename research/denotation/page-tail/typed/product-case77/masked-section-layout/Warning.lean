import Patchelf.CLI.Flags
open Patchelf Elf CLI

def main (argv : List String) : IO Unit := do
  let [src,req,file] := argv | throw (IO.userError "original operand output")
  let original ← IO.FS.readBinFile src
  let final ← IO.FS.readBinFile file
  let a : FlagArgs := {flags := ["--force-rpath"], values := [("--set-rpath",.inr req.toUTF8)]}
  let e := (← IO.ofExcept ((parse original).mapError reprStr)).elf
  let some result := movedPublication? a {forceRpath := true} original e req.toUTF8
    | throw (IO.userError "no proposed publication")
  let (bytes,subject) ← IO.ofExcept result
  unless bytes == final && subject == some final do throw (IO.userError "data or warning subject differs")
  IO.println s!"data and warning equal the published file of {final.size} bytes"
