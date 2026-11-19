import TypedGapInsertion
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat
private def inspect (b : DirectBoundary.Boundary source) := Id.run do
  let view := DynamicView.capturedView b
  let supports := PathStorage.referenceData b view
  let needed (r : Versions.NeedRecord) := (r.coordinate,r.residual.2.2.1.val,r.aux.map fun a => (a.coordinate,a.residual.2.2.2.1.val))
  let rawChecked := b.image.sectionNeeds.all fun n =>
    (DirectBoundary.referenceFields b).contains (n.coordinate+4,4) &&
    n.aux.all fun a => (DirectBoundary.referenceFields b).contains (a.coordinate+8,4)
  let poolChecked := b.image.sectionNeeds.all fun n =>
    supports.contains ((b.image.dynamic.pool.offset,b.image.dynamic.pool.size,n.residual.2.2.1.val),n.filename) &&
    n.aux.all fun a => supports.contains ((b.image.dynamic.pool.offset,b.image.dynamic.pool.size,a.residual.2.2.2.1.val),a.label)
  return s!"runtime={repr (b.image.versions.map needed)};section={repr (b.image.sectionNeeds.map needed)};rawFields={rawChecked};liveStrings={poolChecked};needMeanings={b.image.versions.map Versions.NeedRecord.meaning == b.image.sectionNeeds.map Versions.NeedRecord.meaning};defViews={b.definitions.map SelectedVersionDefinitions.meaning == b.definitionSection.map SelectedVersionDefinitions.meaning}"
private def run (src : Buffer) (path : Text) : Except String (String × ByteArray) := do
  let before ← DirectBoundary.readBoundary src
  let watch ← InsertionContext.watch src before
  let mid ← TypedGapInsertion.step before (some (.runpath,path)) watch
  let dropped ← TypedGapInsertion.step mid.2.val none watch
  return (s!"before {inspect before}\ninsert {inspect mid.2.val}\nremoved {inspect dropped.2.val}",mid.1.toByteArray)
def main (args : List String) : IO Unit := do
  let [input,output,request] := args | throw (IO.userError "INPUT OUTPUT REQUEST")
  let bytes := request.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    match run (Buffer.ofByteArray (← IO.FS.readBinFile input)) ⟨bytes,h⟩ with
    | .ok (observed,out) => IO.FS.writeBinFile output out; IO.println observed
    | .error err => throw (IO.userError err)
  else throw (IO.userError "NUL")
