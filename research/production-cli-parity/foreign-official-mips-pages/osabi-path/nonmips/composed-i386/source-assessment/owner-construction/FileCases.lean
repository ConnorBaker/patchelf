import Patchelf.CLI.Flags
open Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [input,dest,mode] := args | throw (IO.userError "input output mode")
  let force := mode=="force"
  let flags : FlagArgs := {
    flags := if force then ["--force-rpath"] else []
    files := #[input]
    values:=[("--set-rpath",.inr "$ORIGIN/libs".toUTF8),("--set-os-abi",.inl "Linux"),("--output",.inl dest)]}
  flagFile flags {outputPath:=some dest,forceRpath:=force} input
