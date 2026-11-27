import ElfTheory.IndexedSource

open ElfTheory Editor Editor.Header IndexedSource

def paid (src : ByteArray) : Option (PLift (∃ out, IndexedSource.solve? src
    (fun role old => if role == .runpath then "B".toUTF8 else old) = some out)) := do
  let op : Operation := fun role old => if role == .runpath then "B".toUTF8 else old
  let ⟨p,chosen⟩ ← (acquire? src op).attach
  let ds := demands op p.layout p.receipt.2.2
  let pool := p.layout.pool
  let a := "A".toUTF8
  let b := "B".toUTF8
  let ia ← StringPool.stored (pool.bytes src) a
  let ib ← StringPool.stored (pool.bytes src) b
  let val (i : Nat) :=
    (if i == pool.pos+ia.val then some (66 : UInt8)
     else if i == pool.pos+ib.val then some 65
     else p.receipt.2.2.findSome? fun (word,_) => do
       guard (i == word)
       let n ← Word.readAt src word 4
       if n == ia.val then return ib.val.toUInt8
       else if n == ib.val then return ia.val.toUInt8 else none).getD (src[i]?.getD 0)
  let groups := ds.map (NeededPool.Family.options src p.framed ds id p.window [])
  let assignment := (groups.filterMap fun group => group.find? fun q => q.all fun (k,v) => k.read val == v).flatten
  if h : p.window.stop ≤ p.layout.pool.len ∧ Coordinates.Consistent assignment ∧
      (∀ g ∈ groups, ∃ q ∈ g, q ⊆ assignment) ∧
      (∀ d ∈ ds, d.slot.1 + d.slot.2 ≤ src.size ∧ d.pool.stop ≤ src.size) then
    have cap : NeededPool.Family.Source src p.framed ds id p.window [] :=
      ⟨h.1,assignment,h.2.1,by simp,h.2.2.1⟩
    return ⟨by obtain ⟨out,_,hit,_⟩ := from_original p chosen cap h.2.2.2
               exact ⟨out,hit⟩⟩
  else none

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected original DSO"
  unless (paid (← IO.FS.readBinFile file)).isSome do throw <| IO.userError "original has no exchange certificate"
