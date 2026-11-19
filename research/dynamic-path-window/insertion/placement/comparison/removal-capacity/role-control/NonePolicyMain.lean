import SameRootShrink
import HashRoleCheck
open ElfDenotation Growth LocalRoles RoleCore CheckedGapInsertion
private def inspect (original source : Buffer) : Except String String := do
  let elected ← DirectBoundary.readBoundary original
  let watch ← InsertionContext.watch original elected
  let before ← DirectBoundary.readBoundary source
  let old ← meaning before watch
  let mut results : List String := []
  for shrink in [false,true] do
    let target ← if shrink then SameRootShrink.construct source before else FixedRootRemoval.remove source before
    let after ← DirectBoundary.readBoundary target
    let fresh ← meaning after watch
    let certificate := match certify before after none watch with
      | .ok _ => "ok"
      | .error msg => msg
    let others := ({fresh.val with gnu := old.val.gnu} == applyRequest none old.val)
    results := results ++ [s!"shrink={shrink};effect={certificate};otherFieldsSame={others};gnuSame={fresh.val.gnu==old.val.gnu};extent={after.image.layout.program.fileSize.val};root={after.image.layout.program.address.val}"]
  return s!"sourceMeaning=ok;hashRoleProfile={TypedGapInsertion.hashRoleCheck before};" ++ String.intercalate "|" results

def main (args : List String) : IO Unit := do
  let [original,input] := args | throw (IO.userError "ORIGINAL CURRENT")
  let original := Buffer.ofByteArray (← IO.FS.readBinFile original)
  let current := Buffer.ofByteArray (← IO.FS.readBinFile input)
  match inspect original current with
  | .ok msg => IO.println msg
  | .error msg => throw (IO.userError msg)
