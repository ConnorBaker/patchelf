import JointRead
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Research Patchelf.Research.Apps Patchelf.Research.JointWatch

def main (args : List String) : IO Unit := do
  let file :: dest :: text :: tail := args | throw (IO.userError "INPUT OUTPUT TEXT [VA,LENGTH ...]")
  let qs ← tail.mapM fun s => do
    let [a,b] := s.splitOn "," | throw (IO.userError "expected VA,LENGTH")
    let some va := a.toNat? | throw (IO.userError "invalid virtual address")
    let some n := b.toNat? | throw (IO.userError "invalid length")
    pure (Span.mk va n)
  let src ← IO.FS.readBinFile file
  match h : pathNameSource src with
  | .ok (some s) =>
    let found ← IO.ofExcept (qualify src s h qs text.toUTF8 false)
    let p := found.val.1
    IO.FS.writeBinFile dest (emit src p.words)
    IO.println s!"source accepted; {p.indices.length} index words; {p.cleanup.length} cleanup assignments"
  | _ => throw (IO.userError "original roles unavailable")
