import Prepared
open Patchelf.CLI

def main (args : List String) : IO Unit := do
  let src :: outs := args | throw (IO.userError "source proposals")
  let original ← IO.FS.readBinFile src
  for file in outs do
    let proposed ← IO.FS.readBinFile file
    let verb := if file.endsWith "set-rpath" || file.endsWith "rpath-fixed" then "--set-rpath" else "--add-needed"
    let a : FlagArgs := {values := [(verb,.inr "$ORIGIN/../lib/long-directory-name".toUTF8)]}
    let r := (LoadTail.prepared a {} original proposed 4096).map fun (selected,m,o) => (selected.1==proposed,m,o)
    IO.println s!"{file} {repr r}"
