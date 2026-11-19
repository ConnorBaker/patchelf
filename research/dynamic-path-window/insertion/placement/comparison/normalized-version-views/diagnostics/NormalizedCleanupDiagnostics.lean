import DirectOperation
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
private def inspect (src : Buffer) (text : Text) : Except String String := do
  let b ← DirectBoundary.readBoundary src
  let view := DynamicView.capturedView b
  let request := some (RequestedEffects.PathMode.runpath,text)
  let t ← DirectMetadata.computeCaptured b request
  let a ← DirectBoundary.readBoundary t
  let tests := JointOperationSpecification.requestChecksWithMask (pathMask b view request) b a (pathRequest request)
  return s!"failures={repr ((tests.filter fun test => !test.2).map Prod.fst)};counts={tests.length}"
def main (args : List String) : IO Unit := do
  let [f,requested] := args | throw (IO.userError "INPUT REQUEST")
  let xs := requested.toUTF8.data.toList
  if h : ∀ x ∈ xs, x ≠ 0 then
    match inspect (Buffer.ofByteArray (← IO.FS.readBinFile f)) ⟨xs,h⟩ with
    | .ok x => IO.println x
    | .error e => throw (IO.userError e)
  else throw (IO.userError "NUL")
