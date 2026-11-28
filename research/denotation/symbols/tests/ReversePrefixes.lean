import Editor.SymbolRename
import PrefixWriter
import SpellingBatch

open Editor Editor.Header ElfTheory PrefixWriter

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
  let sites ← IO.ofExcept (originalRoles src)
  let target (s : Nat × Dynamic.Role × ByteArray) := (SymbolRename.request renames s.2).2
  let mut cuts : Std.HashSet Nat := ∅
  for s in sites do
    let n := target s
    if n != s.2.2 then
      unless n.size < s.2.2.size && s.2.2.extract 0 n.size == n do throw (IO.userError "not prefix")
      cuts := cuts.insert (s.1+n.size)
  let bytes := pool.file.bytes src
  unless bytes.size == pool.file.len do throw (IO.userError "truncated original pool")
  let value i := if cuts.contains i then 0 else bytes[i]?.getD 0
  let roles := sites.map fun s => (s.1,target s)
  let hashes ← IO.ofExcept (hs.mapM fun h => do
    let rebuild := if h.kind == 5 then SymbolHash.sysv else SymbolHash.gnu
    return (h,← rebuild f (h.file.bytes src) wanted.names))
  let ⟨out,_⟩ ← IO.ofExcept (install src pool roles value hashes (syms.file :: version.toList.map Entry.file))
  unless (← IO.ofExcept (SymbolRename.read out)) == wanted do throw (IO.userError "target mismatch")
  IO.println s!"{sites.length} sites, {cuts.size} cuts, {hs.length} hashes, {out.size} bytes"
  IO.FS.writeBinFile dest out
