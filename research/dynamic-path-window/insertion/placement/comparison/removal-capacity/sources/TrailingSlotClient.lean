import SameRootShrink
open ElfDenotation Growth LocalRoles RoleCore
private def check (src mid : Buffer) : Except String String := do
  let before ← DirectBoundary.readBoundary src
  let watch ← InsertionContext.watch src before
  let live ← DirectBoundary.readBoundary mid
  let req : RequestedEffects.PathMode × Text := (.runpath,⟨"/example".toUTF8.data.toList,by decide⟩)
  let one (compact : Bool) := do
    let removed ← if compact then SameRootShrink.construct mid live else PathWindowEdit.removeFirst mid live false
    let old ← DirectBoundary.readBoundary removed
    let _ ← CheckedGapInsertion.certify live old none watch
    let again ← PathWindowEdit.realize removed (some req) false
    let fresh ← DirectBoundary.readBoundary again.val
    let _ ← CheckedGapInsertion.certify old fresh (some req) watch
    return s!"ok;extent={fresh.image.layout.program.fileSize.val};live={fresh.image.dynamic.rows.length}"
  let showResult := fun (e : Except String String) => match e with | .ok x => x | .error m => m
  return s!"fixed={showResult (one false)};compact={showResult (one true)}"
def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "ORIGINAL MIDDLE")
  let orig := Buffer.ofByteArray (← IO.FS.readBinFile a)
  let mid := Buffer.ofByteArray (← IO.FS.readBinFile b)
  IO.println (repr (check orig mid))
