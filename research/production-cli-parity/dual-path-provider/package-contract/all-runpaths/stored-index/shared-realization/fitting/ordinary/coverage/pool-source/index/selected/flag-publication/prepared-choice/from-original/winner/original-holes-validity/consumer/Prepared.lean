import Patchelf.CLI.Flags
open Patchelf Elf CLI
def main (args : List String) : IO Unit := do
  let srcFile :: candidates := args | throw (IO.userError "ORIGINAL OUTPUT...")
  let src ← IO.FS.readBinFile srcFile
  let raw := "$ORIGIN/../lib".toUTF8
  let a : FlagArgs := { flags := ["--force-rpath"], values := [("--set-rpath",.inr raw)] }
  let o : Options := {forceRpath:=true}
  let some original ← IO.ofExcept (ClassView.pathNameSource src) | throw (IO.userError "no source roles")
  for file in candidates do
    let candidate ← IO.FS.readBinFile file
    let prepared := pathOrNeededBytes a o src candidate
    let mapped := ClassView.MappedPathSet.check src original raw true candidate
    let verdict := fun (value : Except String ByteArray) => match value with
      | .ok b => if b == candidate then "same" else "other"
      | .error reason => reason
    IO.println s!"{file}\t{verdict (prepared.map Prod.fst)}\t{verdict mapped}"
