import Patchelf.CLI.Flags
open Patchelf Elf CLI
def main (args : List String) : IO Unit := do
  let [src,raw,out] := args | throw (IO.userError "file raw-file out")
  let data ← IO.FS.readBinFile raw
  let a : FlagArgs := {values := [("--set-rpath", .inr data),("--output", .inl out)], files := #[src]}
  flagFile a {outputPath := some ⟨out⟩} ⟨src⟩
