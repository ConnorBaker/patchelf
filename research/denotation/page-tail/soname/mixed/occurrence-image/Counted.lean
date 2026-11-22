import Patchelf.CLI.Flags
open Patchelf.CLI
def main (argv : List String) : IO Unit := do
  let [src,dest,name,counted] := argv | throw (IO.userError "args")
  let raw ← IO.FS.readBinFile counted
  let a : FlagArgs := {flags := ["--force-rpath"], values := [("--set-soname",.inr name.toUTF8),
    ("--set-rpath",.inr raw),("--output",.inl dest)], files := #[src]}
  flagFile a {forceRpath := true,outputPath := some dest} src
