import Patchelf.CLI.Flags
open Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [src,dst,p,n] := args | throw (IO.userError "source destination path-file name-file")
  let a : FlagArgs := { values := [("--set-rpath",.inr (← IO.FS.readBinFile p)),
    ("--add-needed",.inr (← IO.FS.readBinFile n)),("--output",.inl dst)] }
  flagFile a {outputPath := some dst} src
