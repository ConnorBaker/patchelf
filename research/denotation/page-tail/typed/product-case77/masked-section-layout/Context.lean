import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView

def main (args : List String) : IO Unit := do
  for line in (← IO.FS.lines args.head!) do
    let [original,req,target] := line.splitOn "\t" | throw (IO.userError "invalid row")
    let src ← IO.FS.readBinFile original
    let out ← IO.FS.readBinFile target
    let raw := req.toUTF8
    let some source ← IO.ofExcept (pathNameSource src) | throw (IO.userError "original roles absent")
    let a : FlagArgs := {flags := ["--force-rpath"], values := [("--set-rpath",.inr raw)]}
    let describe := fun (q : Except String ByteArray) => match q with
      | .ok v => if v == out then "same" else "changed"
      | .error e => e
    IO.println s!"{target}\t{describe (MappedPathSet.check src source raw true out)}\t{describe ((pathOrNeededBytes a {forceRpath := true} src out).map Prod.fst)}"
