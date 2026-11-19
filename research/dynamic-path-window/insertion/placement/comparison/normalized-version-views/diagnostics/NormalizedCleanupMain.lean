import DirectOperation
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
private def inspect (src : Buffer) (text : Text) : Except String String := do
  let b ← DirectBoundary.readBoundary src
  let view := DynamicView.capturedView b
  let some record := b.image.sectionNeeds.head? | throw "no Need"
  let some aux := record.aux.head? | throw "no Aux"
  let index := aux.residual.2.2.2.1.val
  let site := b.image.dynamic.pool.offset+index
  let desired := some (RequestedEffects.PathMode.runpath,text)
  let compiled := pathPoolPlan b view desired
  let listed := (PathStorage.referenceData b view).contains
    ((b.image.dynamic.pool.offset,b.image.dynamic.pool.size,index),aux.label)
  let actual := match DirectOperation.runPath src desired with
    | .ok _ => "ok" | .error e => e
  return s!"index={index};site={site};source={src.byte site};hasStringUse={listed};reclaim={PathStorage.reclaim b view site};seed={pathSeed b view desired site};pool={compiled.bytes[index]!};checkedPath={actual}"
def main (args : List String) : IO Unit := do
  let [file,request] := args | throw (IO.userError "SOURCE REQUEST")
  let bytes := request.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    match inspect (Buffer.ofByteArray (← IO.FS.readBinFile file)) ⟨bytes,h⟩ with
    | .ok result => IO.println result
    | .error msg => throw (IO.userError msg)
  else throw (IO.userError "NUL")
