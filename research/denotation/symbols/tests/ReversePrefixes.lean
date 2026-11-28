import Editor.SymbolRename

open Editor Editor.Header

/-- Reverse the official two-column map on an unmarked ELF when each old index
    already starts with the wanted name. The ordinary writer frames both tables. -/
def main (args : List String) : IO Unit := do
  let [file,rules,dest] := args | throw (IO.userError "file rules dest")
  let src ← IO.FS.readBinFile file
  if Dynamic.cacheMarker src then throw (IO.userError "expected an unmarked source")
  let mut renames : SymbolRename.NameMap := ∅
  for line in (← IO.FS.readFile rules).splitOn "\n" do
    if let [short,long] := line.splitOn " " then renames := renames.insert long.toUTF8 short.toUTF8
  let (syms,pool,version,hs) ← IO.ofExcept (Dynamic.symbolOwners src)
  let f := format src
  let old ← IO.ofExcept (SymbolRename.read src)
  let wanted := SymbolRename.renamed old renames
  let edits ← IO.ofExcept (Dynamic.symbolRows src syms pool version fun _ p n => do
    let new := renames.getD n n
    if n == new then return none
    unless new.size < n.size && n.extract 0 new.size == new do throw "not prefix"
    let i ← f.read src p 4
    return some (pool.file.pos + i + new.size, ByteArray.mk #[0]))
  let short := emit src (edits.toList.filterMap id)
  let hashes ← IO.ofExcept (hs.mapM fun h => do
    let rebuild := if h.kind == 5 then SymbolHash.sysv else SymbolHash.gnu
    return (h,← rebuild f (h.file.bytes src) wanted.names))
  let out ← IO.ofExcept (Dynamic.writeSymbolTables src ((pool,pool.file.bytes short)::hashes) false)
  unless (← IO.ofExcept (SymbolRename.read out)) == wanted do throw (IO.userError "target mismatch")
  IO.println s!"{edits.size} rows, {(edits.toList.filterMap id).length} writes, {hs.length} hashes, {out.size} bytes"
  IO.FS.writeBinFile dest out
