import Patchelf.CLI.Flags
open Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [name,req,dest,mode] := args | return
  let raw ← IO.FS.readBinFile req
  let force := mode == "force"
  flagFile {flags := if force then ["--force-rpath"] else [], values := [("--set-rpath",.inr raw),("--output",.inl dest)]}
    {forceRpath := force, outputPath := some dest} name
