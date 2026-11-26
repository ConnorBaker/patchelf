import ElfTheory.Replacement

open ElfTheory Editor.Header

/-- Read a source-selected virtual extent through this file's unique nominal
    backing when its readable effective 4 KiB page mappings select the same bytes. -/
private def fixedAddress (area : Area) (file : ByteArray) : Option ByteArray := do
  let (_, ps) ← (table file (file.extract 0 64) true).toOption
  let bytes ← ((NeededRead.backing ps.toList area.pos area.len).run.run file).toOption
  guard (compatible ps 4096 && filePagesWith ps 4096 (fun flags => flags &&& 4 != 0)
    bytes.pos area.pos area.len)
  return bytes.bytes file

def main (args : List String) : IO UInt32 := do
  let files ← args.mapM (fun (path : String) => IO.FS.readBinFile path)
  let some [before, after, other] := files.mapM (Replacement.observe PoolUses.query) | return 1
  let counts := fun (o : PoolUses.Observation) =>
    (o.1.length, o.2.length, o.1.count "libold.so".toUTF8)
  IO.println (repr ([before, after, other].map counts))
  IO.println s!"complete archived and upstream observations equal: {after == other}"
  let [object] := (before.2.map Prod.fst).eraseDups | return 1
  let some [a,b,c] := files.mapM (fixedAddress object) | return 1
  IO.println s!"original VA {object.pos}, size {object.len}, mapped bytes {repr [a.data,b.data,c.data]}"
  return if a == "libold.so".toUTF8.push 0 && b == a && c == "ZZZZZZZZZZ".toUTF8 &&
    after == other && counts before == (8, 2, 1) && counts after == (7, 0, 0) &&
    counts other == (7, 0, 0) then 0 else 1
