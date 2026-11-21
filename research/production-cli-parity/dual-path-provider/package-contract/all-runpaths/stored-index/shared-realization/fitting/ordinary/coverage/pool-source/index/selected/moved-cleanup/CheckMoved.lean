import MovedSites
open Patchelf Elf ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [path,mid,clean] := args | throw (IO.userError "FILE RAW CLEAN")
  let src ← IO.FS.readBinFile path
  let result ← IO.ofExcept (Moved.qualify src "$ORIGIN/../lib".toUTF8)
  let o ← IO.ofExcept (Moved.observe result)
  for base in [o.selected.original,o.selected.copy] do
    let values := (List.finRange (o.selected.name.size+1)).map fun i =>
      ((Moved.wanted result base o.selected.name i).getD (Moved.spellingByte o.selected.name i)).toNat
    IO.println s!"site {base} {values}"
  for (area,payload) in result.words do
    IO.println s!"write {area.pos} {area.len} {payload.data.toList}"
  IO.println s!"protected {result.protectedRanges.length}"
  IO.FS.writeBinFile mid result.middle
  IO.FS.writeBinFile clean result.clean
