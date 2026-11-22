import Compact
open Patchelf Elf CLI
def main (args : List String) : IO Unit := do
  let [src, requested, dest] := args | throw (IO.userError "source, path, output")
  let data ← IO.FS.readBinFile src
  let pe ← IO.ofExcept ((parse data).mapError reprStr)
  let raw := requested.toUTF8
  let some a := storedMode? data raw pe.elf true | throw (IO.userError "previous computation refused")
  let some b := StoredCompact.storedMode data raw pe.elf true | throw (IO.userError "compact computation refused")
  unless a == b do throw (IO.userError "output differs")
  IO.FS.writeBinFile dest b
