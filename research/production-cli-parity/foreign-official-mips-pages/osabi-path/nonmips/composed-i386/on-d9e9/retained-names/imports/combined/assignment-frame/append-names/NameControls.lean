import SymbolPrefixNames
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected original")
  let f := (← IO.ofExcept <| view (← IO.FS.readBinFile file)).format
  let pool := ByteArray.mk #[0,65,0,65,0]
  let row := (ByteArray.mk (Array.replicate f.symbol.size 0)).set! 0 1
  let full := ((StringTable.mk pool).appendPathBytes "B".toUTF8).bytes
  let old ← IO.ofExcept <| StoredRunpath.names f row pool
  for (label,other) in [("value byte",row.set! 4 7),("duplicate spelling",row.set! 0 3)] do
    let target ← IO.ofExcept <| StoredRunpath.names f other full
    unless old==target && old==#[some "A".toUTF8] && row != other do
      throw (IO.userError "control failed")
    IO.println s!"{label}: equal successful names, unequal table bytes"
