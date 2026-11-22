import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def main (args : List String) : IO Unit := do
  let [original,proposal] := args | throw (IO.userError "original proposal")
  let src ← IO.FS.readBinFile original
  let out ← IO.FS.readBinFile proposal
  let .ok pe := parse src | throw (IO.userError "source parse")
  let r := moveOrdinaryPoolUsing src pe.elf "$ORIGIN/../lib/long-directory-name".toUTF8 (fun _ => pure out) true false
  match r with
  | .error e => IO.println e
  | .ok b => IO.println s!"accepted unchanged={out==b}"
