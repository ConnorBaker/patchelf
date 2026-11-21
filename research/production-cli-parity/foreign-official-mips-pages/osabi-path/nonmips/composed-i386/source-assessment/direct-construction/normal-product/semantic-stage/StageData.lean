import Patchelf.Elf.SourceInsertion.ComputedStage
open Patchelf Elf ClassView StoredNeeded Research Growth ClassWrites
namespace PoolAppend.Comparison

/-- Common observable result at the point the source allocator returns. -/
def data (o : Source src text) (page tab sizeRow stop tag : Nat) : Except String (Nat × Words) := do
  let page' := max 1 page
  let d := advance o.v src o.area page'
  letI : Decidable (FitsGeometry o.v src o.area page' (fun _ => False)) := by
    unfold FitsGeometry Origin.canMove Fits
    simp only [false_implies, implies_true]
    infer_instance
  if FitsGeometry o.v src o.area page' (fun _ => False) ∧ free o.v src o.area=false ∧ 0<d ∧
      FitsAll (moveSlots o.v o.move) src.size ∧ FitsAll (loadSlots o.v o.load o.loadSize) src.size ∧
      Licensed src (o.words d) [o.dyn.file] then do
    let xs := (o.dynamicFields tab sizeRow stop tag).map (ScheduleStudy.origin o.v.format)
    letI : Decidable (∀ x ∈ xs, Fits x.schema x.base src.size x.slot x.value) := by unfold Fits; infer_instance
    if ∀ x ∈ xs, Fits x.schema x.base src.size x.slot x.value then do
      let own ← SymbolOwners.selections o.v src #[o.move]
      return (d,own ++ o.dynamicWords tab sizeRow stop tag ++ o.words d)
    else throw "DYNAMIC scalar assignment exceeds original source bounds"
  else throw "insufficient source allocation, field or DYNAMIC read rights"
end PoolAppend.Comparison
