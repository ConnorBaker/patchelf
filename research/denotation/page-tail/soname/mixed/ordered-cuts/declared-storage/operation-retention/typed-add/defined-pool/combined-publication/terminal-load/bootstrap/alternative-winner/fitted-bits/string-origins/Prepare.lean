import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI

def main (args : List String) : IO Unit := do
  let [src, out, text, dest] := args | throw (IO.userError "source proposed request destination")
  let original ← IO.FS.readBinFile src
  let proposed ← IO.FS.readBinFile out
  let a : FlagArgs := {values := [("--set-rpath", .inr text.toUTF8), ("--output", .inl dest)], files := #[src]}
  publishPathOrNeeded a {outputPath := some dest} src original proposed
