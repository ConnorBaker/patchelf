import ObservedRemoval
open ElfDenotation Growth DirectBoundary JointOperationSpecification
open ElfDenotation.DirectSpecification
def main (args : List String) : IO Unit := do
  let [left, right] := args | throw (IO.userError "SOURCE RESTORED")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile left)
  let dst := Buffer.ofByteArray (← IO.FS.readBinFile right)
  let test : Except String String := do
    let a ← readBoundary src
    let b ← readBoundary dst
    let p ← GlibcPHTObserver.image 65536 0 a.image
    let q ← GlibcPHTObserver.image 65536 0 b.image
    let x ← ObservedRemoval.projection src a.image 65536
    let y ← ObservedRemoval.projection dst b.image 65536
    let version := fun (im : SharedDocument.Image) => im.versions.map SharedFormat.Versions.NeedRecord.meaning
    return s!"ordered entries {entriesMeaning a.image == entriesMeaning b.image}, version needs {version a.image == version b.image}, PHT {p}/{q}, RX {x == y}"
  match test with
  | .error e => throw (IO.userError e)
  | .ok t => IO.println t
