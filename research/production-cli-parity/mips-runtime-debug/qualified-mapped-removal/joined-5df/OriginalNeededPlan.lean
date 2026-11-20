import Patchelf.Elf.ClassNeeded

namespace Patchelf.Elf.ClassView.OriginalNeededPlan

private def original (input : ByteArray) (names : List ByteArray) (paths : Bool) :
    Except String (NeededRemovalPlan input) := do
  let ⟨v,selected⟩ ← StoredNeeded.marked (view input)
  let dyn ← v.section input ".dynamic"
  let pool ← v.section input ".dynstr"
  let refs ← v.dynamicStrings input
  need ((← runtimeStrings v input) == refs) "source runtime string meanings differ"
  let rows ← v.format.rows input dyn.file
  let table : StringTable := ⟨pool.file.bytes input⟩
  let words ← DynamicRows.assignments input v.format ⟨dyn.file,rows⟩ fun (tag,value) => do
    if tag == 1 then
      let some name := table.lookup value | throw "invalid NEEDED name"
      return !names.contains name
    return !(paths && (tag == 15 || tag == 29))
  return ⟨v,selected,refs,words⟩

theorem same (input : ByteArray) (names : List ByteArray) (paths : Bool) :
    planNeededRemoval input names paths = original input names paths := rfl

private def originalRemove (input : ByteArray) (libs : List ByteArray) (paths : Bool := false) :
    Except String ByteArray := do
  if !paths && libs.isEmpty then return input
  if paths && libs.isEmpty then return ← removePaths input
  let plan ← original input libs paths
  let expected := keptDynamicStrings libs paths plan.before
  if expected == plan.before then return input
  let out := StoredNeeded.emit input plan.words
  let target ← view out
  need ((← target.dynamicStrings out) == expected && (← runtimeStrings target out) == expected)
    "NEEDED removal readback differs"
  return out

theorem same_remove (input : ByteArray) (names : List ByteArray) (paths : Bool) :
    removeDynamicStringsBytes input names paths = originalRemove input names paths := rfl

end Patchelf.Elf.ClassView.OriginalNeededPlan
