import ClaimedOverlay
import PlacementByteFrame
namespace ElfDenotation.GapInsertion.PlacementFrame
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization DirectMetadata SharedDefinitionProbe UsefulConstruction

/-- Only source computations occur here. Each write covering an elected byte
must carry its original value; disjointness is a sufficient special case. -/
def Compatible (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) (rx rw relro dyn : Program)
    (ri wi li di sym got sectionSym poolSectionSym : Nat) (kept : Nat → Bool) : Prop :=
  (∀ pair ∈ sourceFields reuse source before mode path rx rw relro ri wi li di sym got sectionSym poolSectionSym,
    ∀ i : Fin 8, kept (pair.1+i.val) = true →
      (scalar64 before.image.order).symm (UInt64.ofNat pair.2) i = source.byte (pair.1+i.val)) ∧
  ∀ prepared, preparePath before (some (mode,path)) = .ok prepared →
    ∀ component, terminatedPathDynamic (sourceAllocation reuse source before mode path rx rw relro dyn wi li prepared.val)
        before prepared.val = .ok component →
      (∀ pair ∈ component.wireRows.zipIdx, ∀ i : Fin 16,
        kept (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li+pair.2*16+i.val) = true →
        (Schema.interpret before.image.order (dynamic .elf64)).symm pair.1 i =
          source.byte (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li+pair.2*16+i.val)) ∧
      ∀ i : Fin prepared.val.pool.bytes.size, kept (rx.offset.val+rx.fileSize.val+i.val) = true →
        prepared.val.pool.bytes[i.val] = source.byte (rx.offset.val+rx.fileSize.val+i.val)

/-- Source usefulness and source-value agreement imply actual construction and
preservation on any designated file-byte support, including equal overlaps. -/
theorem construct_frame
    (conditions : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym)
    (compatible : Compatible reuse source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym kept) :
    ∃ target, constructWithReuse reuse source before mode path = .ok target ∧ target.size = source.size ∧
      ∀ point, point < source.size → kept point = true → target.byte point = source.byte point := by
  obtain ⟨prepared,preparedEq,component,rendered,fields,fieldsEq,rows,rowsEq,pool,poolEq,built,sizeEq⟩ :=
    construct_schedule reuse conditions
  have poolSizeEq : prepared.val.pool.bytes.size = requestedPoolSize before mode path := prepared.property.pool_size
  have dynSizeEq : (prepared.val.dynamicPlans.length+1)*16 = requestedDynamicSize before mode path := by
    rw [prepared.property.count]; rfl
  let assignments := sourceFields reuse source before mode path rx rw relro ri wi li di sym got sectionSym poolSectionSym
  have fieldsEq' : assignments.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok fields := by
    simpa only [assignments,sourceFields,poolSizeEq,dynSizeEq] using fieldsEq
  have resources : ∀ pair ∈ assignments, pair.2 < 2^64 ∧ pair.1+8 ≤ source.size := conditions.scalarResources
  obtain ⟨rowBytes,poolBytes⟩ := compatible.2 prepared preparedEq component rendered
  refine ⟨_,built,sizeEq,?_⟩
  intro point inside elected
  exact schedule_byte_frame source before.image.order assignments fields rows pool (dynamic .elf64) component.wireRows
    resources fieldsEq' rowsEq poolEq kept compatible.1 rowBytes poolBytes inside elected
end ElfDenotation.GapInsertion.PlacementFrame
