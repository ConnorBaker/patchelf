import Editor.SymbolRename
import ElfTheory.NeededPool
import ElfTheory.Removal
open ElfTheory Editor Editor.Header NeededRead NeededPool

def comparison (src old target : ByteArray) : Option ByteArray := do
  let o ← Removal.original? src
  let l ← VersionOwners.Runtime.route src
  let (sym,str,vers,hs) ← (Dynamic.symbolOwners src).toOption
  guard (str.file == l.pool && o.root.strings == l.pool && o.root.linked == l.pool)
  let f := o.root.f
  let rows ← (Dynamic.symbolRows src sym str vers fun _ p n => pure (p,n)).toOption
  let ns := rows.map Prod.snd
  guard (!(ns.contains target) && ns.contains old)
  let wanted := ns.map fun n => if n == old then target else n
  for h in hs do
    let read := SymbolHash.observe f (h.kind != 5) (h.file.bytes src)
    let index ← (read ns).toOption
    guard ((read wanted).toOption == some index)
  let sites := rows.toList.filterMap fun (p,n) => if n == old then some (⟨p,4⟩ : Area) else none
  let first ← sites.head?
  let j ← Word.readAt src first.pos 4
  guard (sites.all fun s => Word.readAt src s.pos 4 == some j)
  let win : Area := ⟨j,old.size+1⟩
  let rawPool := str.file.bytes src
  let rawWin := {win with pos := str.file.pos+j}
  let roles ← (Dynamic.observe src).toOption
  let untouched := (roles.filterMap fun (r,n) => if r == .symbol && n == old then none else some n).eraseDups
  let preserveNames := (List.range rawPool.size).filterMap fun i => do
    let n ← Indirect.spelling rawPool i
    guard (untouched.contains n)
    return (⟨str.file.pos+i,n.size+1⟩ : Area)
  let grant ← Removal.subscribers? src o.root o.rows (rawWin::sites)
  let dem (s : Area) : Family.Demand := ⟨(s.pos,s.len),str.file,fun _ => target⟩
  let out ← Family.realize? src {l with frame := l.frame ++ preserveNames ++ grant} sites dem win []
  let checked ← (Dynamic.writeSymbolTables src [(sym,sym.file.bytes out),(str,str.file.bytes out)] true).toOption
  guard (out == checked)
  return out

def main (args : List String) : IO Unit := do
  let [src,path] := args | throw (IO.userError "original and output")
  let bytes ← IO.FS.readBinFile src
  let some out := comparison bytes "vAb".toUTF8 "vBA".toUTF8 | throw (IO.userError "original has no assignment")
  let map := (∅ : SymbolRename.NameMap).insert "vAb".toUTF8 "vBA".toUTF8
  let before ← IO.ofExcept (SymbolRename.read bytes)
  unless (SymbolRename.read out).toOption == some (SymbolRename.renamed before map) do throw (IO.userError "fresh reading differs")
  IO.FS.writeBinFile path out
