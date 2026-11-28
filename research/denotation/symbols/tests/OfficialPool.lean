import ElfTheory.FirstPath
import Editor.SymbolRename

open Editor Editor.Header ElfTheory

/-- Substitute index words, pool, roots and the derived lookup index using the
    independently prepared compact roster. Omit the dummy RUNPATH row. -/
private def publish (src : ByteArray) (layout : NeededRead.Layout) (name : ByteArray)
    (p : FirstPath.Plan src name) (mapFile workDir : String) : IO Unit := do
  let mut renames : SymbolRename.NameMap := ∅
  for line in (← IO.FS.readFile mapFile).splitOn "\n" do
    if let [old, fresh] := line.splitOn " " then renames := renames.insert old.toUTF8 fresh.toUTF8
  let table ← IO.FS.readBinFile (workDir ++ "/table")
  let indexed ← IO.FS.readBinFile (workDir ++ "/indices")
  unless indexed.size == src.size && table.size == p.payload.size do throw (IO.userError "width mismatch")
  let wanted := SymbolRename.renamed (← IO.ofExcept (SymbolRename.read src)) renames
  let (_,_,_,hashes) ← IO.ofExcept (Dynamic.symbolOwners src)
  let f := format src
  let indices ← hashes.mapM fun h => do
    let rebuild := if h.kind == 5 then SymbolHash.sysv else SymbolHash.gnu
    let bytes ← IO.ofExcept (rebuild f (h.file.bytes src) wanted.names)
    return (h.file.pos,bytes)
  let pad := ByteArray.mk (Array.replicate (p.pos-src.size) 0)
  let writes := p.metadata ++ [(p.installAt,pad ++ table ++ p.tailData),
    f.putWord layout.poolPointerWord 0 p.va, f.putWord layout.poolSizeWord 0 table.size] ++ indices
  let out := emit indexed writes
  IO.FS.writeBinFile (workDir ++ "/out") out
  match SymbolRename.read out with
  | .ok actual => IO.println s!"fresh broader reading matches={actual == wanted}"
  | .error e => IO.println s!"fresh broader refusal: {e}"

/-- Offer the official symbol-map width to the existing dependency and first-RUNPATH
    constructors. The dummy path asks for the same allocation, not a symbol rename. -/
def main (args : List String) : IO Unit := do
  let file :: requested :: publication := args | throw (IO.userError "FILE WIDTH [MAP CASE-DIR]")
  let some width := requested.toNat? | throw (IO.userError "bad width")
  let src ← IO.FS.readBinFile file
  let some layout := VersionOwners.Runtime.route src | throw (IO.userError "no runtime table")
  for moved in [false, true] do
    IO.println s!"TableExtent moved={moved} offered={(TableExtent.acquire? src layout width moved).isSome}"
  unless width > layout.pool.len + 1 do throw (IO.userError "expected growth")
  let name := ByteArray.mk (Array.replicate (width - layout.pool.len - 1) 120)
  let some (o, pool) := FirstPath.original? src name | throw (IO.userError "no original")
  IO.println s!"original table {pool.file.pos}/{pool.file.len}"
  for resident in [false, true] do
    for i in [:o.root.programs.size] do
      let some pos := FirstPath.position? o pool width i [] resident | continue
      let some loc := ExtendedLoad.offer? src o.root.programs i pos (pool.file.len + name.size + 1)
        | continue
      let some p := FirstPath.bind? src name o pool loc [] | continue
      let maps := pageSizes.map (FirstPath.preservesMap o.root.programs p.programs)
      let actual := FirstPath.candidate? o pool name [] i resident
      IO.println s!"resident={resident} LOAD={i} at={pos} va={loc.va} pages={maps}"
      IO.println s!"permitted={p.permitted} bounds={p.held.all (·.stop ≤ src.size)} preserves={preserves src p.held p.writes} candidate={actual.isSome}"
      if let [mapFile, workDir] := publication then
        if let some result := actual then publish src layout name result.val mapFile workDir
