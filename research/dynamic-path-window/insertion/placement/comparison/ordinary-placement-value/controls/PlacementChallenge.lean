import TypedGapInsertion
open ElfDenotation Growth Growth.FormatSpec LocalRoles RoleCore
open GapInsertion TypedGapInsertion

local instance : DecidableEq NameOnly.RuntimeCore.Dynamic :=
  inferInstanceAs (DecidableEq (Fin (256^8) × Fin (256^8) × PUnit))

deriving instance DecidableEq for GapPlacement

def inspectFile (src : Buffer) : Except String (GapPlacement × ByteArray × ByteArray) := do
  let doc ← DirectBoundary.readBoundary src
  let t : Text := ⟨[47,112],by decide⟩
  let p ← placement true src doc .runpath t
  let w ← InsertionContext.watch src doc
  let pre ← InsertionContext.observe src doc w
  let s ← scheduleWithReuse true src doc .runpath t
  let target := s.emit src
  let after ← DirectBoundary.readBoundary target
  let post ← InsertionContext.observe target after w
  return (p,pre.watched,post.watched)

def main (args : List String) : IO Unit := do
  let [file,changedFile] := args | throw (IO.userError "input pair")
  let a ← IO.ofExcept <| inspectFile (Buffer.ofByteArray (← IO.FS.readBinFile file))
  let b ← IO.ofExcept <| inspectFile (Buffer.ofByteArray (← IO.FS.readBinFile changedFile))
  unless decide (a.1 = b.1) && a.2.1 != b.2.1 && a.2.1 == a.2.2 && b.2.1 == b.2.2 do
    throw (IO.userError "counterexample failed")
  IO.println s!"equal complete placements, unequal elected source reads, both target reads retain their source ({a.2.1.size} bytes)"
