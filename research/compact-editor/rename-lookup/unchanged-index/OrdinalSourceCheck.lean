import ElfTheory.OrdinalRenameSource
open ElfTheory OrdinalRename Coordinates NeededPool Editor.Header

/-- An original operand assignment supplies a model directly to each inverse.
    Compare only prompted coordinates, without materializing or running the editor. -/
def qualifies (src old target : ByteArray) (o : Offer src) (index : Nat) : Bool := Id.run do
  let word := o.root.f.encode index 4
  let bs := target.push 0
  let coords (i : Nat) := (o.sites.findSome? fun p => if p ≤ i then word[i-p]? else none) <|>
    (if o.original.pool.pos+index ≤ i then bs[i-o.original.pool.pos-index]? else none) <|> src[i]?
  let file := fun i => (coords i).getD 0
  return supported src old target o file

def main (args : List String) : IO Unit := do
  let [path,idx] := args | throw <| IO.userError "ELF proposed_index"
  let bytes ← IO.FS.readBinFile path
  let some o := offer? bytes "vAb".toUTF8 "vBA".toUTF8 | throw <| IO.userError "no original offer"
  IO.println <| qualifies bytes "vAb".toUTF8 "vBA".toUTF8 o idx.toNat!
