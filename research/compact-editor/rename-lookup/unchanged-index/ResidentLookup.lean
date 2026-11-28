import Editor.SymbolRename
open Editor Header

/-- The boolean certifies the hash index on the original; the unqualified bytes are also returned as an explicit negative control. -/
def direct (src old newName : ByteArray) : Except String (ByteArray × Bool × Nat × List (Nat × Bool)) := do
  let (sym,str,version,hashes) ← Dynamic.symbolOwners src
  let f := Header.format src
  let some ⟨idx,_⟩ := StringPool.stored (str.file.bytes src) newName | throw "absent target"
  let rows ← Dynamic.symbolRows src sym str version fun i _ n => pure (i,n)
  let names := rows.map Prod.snd
  unless names.contains old && !names.contains newName do throw "old absent or occupied target"
  let wanted := names.map fun n => if n == old then newName else n
  let views ← hashes.mapM fun h => do
    let obs := SymbolHash.observe f (h.kind != 5) (h.file.bytes src)
    let prior ← obs names
    return (h.kind, (obs wanted).toOption == some prior)
  let writes := rows.toList.filterMap fun (i,n) =>
    if n == old then some (i*f.pick 16 24,f.encode idx 4) else none
  let raw := emit (sym.file.bytes src) writes
  let out ← Dynamic.writeSymbolTables src [(sym,raw)] true
  return (out,views.all Prod.snd,idx,views)

def main (args : List String) : IO Unit := do
  let [original, newName, out] := args | throw (IO.userError "original, target, output")
  let src ← IO.FS.readBinFile original
  let old := "vAb".toUTF8
  let target := newName.toUTF8
  let (changed,agree,idx,views) ← IO.ofExcept (direct src old target)
  let renames := (∅ : SymbolRename.NameMap).insert old target
  let wanted := SymbolRename.renamed (← IO.ofExcept (SymbolRename.read src)) renames
  IO.println s!"{original} {newName} idx={idx} hash reads {repr views} same GNU hash {SymbolHash.gnuHash old == SymbolHash.gnuHash target}, original qualifier {agree}, public observation {(SymbolRename.read changed).toOption == some wanted}"
  IO.FS.writeBinFile out changed
