import GrowthEdit
import ElfTheory.VersionEdit

open ElfDenotation ElfDenotation.Growth ElfTheory

/-- Research comparison on a file admitted by the existing RUNPATH growth constructor.
    The intermediate pathname is never published. -/
def replacement (src old newName : ByteArray) : Option ByteArray := do
  let original ← VersionOwners.observe src
  let change := VersionEdit.change fun s => if s == old then newName else s
  if original.all (fun (r,s) => change r s == s) then return src
  let file := Buffer.ofByteArray src
  let p ← (Growth.plan file (← ByteString.checked newName.data.toList)).toOption
  let staged := (Growth.execute file p).toByteArray
  VersionEdit.transform? staged (fun r s =>
    if r == .runpath then p.source.runpath.toByteArray else change r s) ⟨0,0⟩

def main (args : List String) : IO UInt32 := do
  let [src,dst,old,newName] := args | return 2
  let some out := replacement (← IO.FS.readBinFile src) old.toUTF8 newName.toUTF8 | return 1
  IO.FS.writeBinFile dst out
  return 0
