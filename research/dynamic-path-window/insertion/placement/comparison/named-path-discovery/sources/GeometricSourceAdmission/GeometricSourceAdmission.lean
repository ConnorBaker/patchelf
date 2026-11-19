import GeometricQueryFamily
import NamedPayloadSchedule
import NamedSelectedAddress
namespace ElfDenotation.TypedGapInsertion.GeometricSourceAdmission
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion

def geometry? (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) (rx rw relro : Program)
    (ri wi li di sym got ss ps : Nat) : Bool :=
  decide (64 ≤ before.image.header.phoff.val) &&
  ((sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps).drop 17).all
    (fun p => GeometricQueryFamily.clear before.image.header p.1 8) &&
  GeometricQueryFamily.clear before.image.header
    (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li)
    (requestedDynamicSize before mode path) &&
  GeometricQueryFamily.clear before.image.header (rx.offset.val+rx.fileSize.val)
    (requestedPoolSize before mode path)

theorem source_accepts
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (geometry : geometry? reuse source before mode path rx rw relro ri wi li di sym got ss ps = true) :
    NamedSelectedAddress.sourceAccepts reuse source before mode path = .ok true := by
  obtain ⟨prep,_,comp,_,writes,programs,post,rows,pool,scheduled,_,phtEq,suffixEq,rowsEq,poolEq,postEq⟩ :=
    payload_schedule c
  simp only [geometry?,Bool.and_eq_true,decide_eq_true_eq] at geometry
  obtain ⟨⟨⟨afterHeader,scalars⟩,dynamicClear⟩,poolClear⟩ := geometry
  have poolSize : prep.val.pool.bytes.size = requestedPoolSize before mode path := prep.property.pool_size
  have dynamicSize : comp.wireRows.length*16 = requestedDynamicSize before mode path := by
    rw [TerminatedDynamic.wireRows_length,prep.property.count]
    rfl
  have masks := GeometricQueryFamily.source_masks before
    ((sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps).drop 17)
    programs comp.wireRows (fun i => prep.val.pool.bytes[i.val]) writes.pht post rows pool
    phtEq postEq rowsEq poolEq afterHeader (List.all_eq_true.mp scalars)
    (by simpa only [dynamicSize] using dynamicClear) (by simpa only [poolSize] using poolClear)
  have accepted : NamedSelectedAddress.accepts before writes = true := by
    simp only [NamedSelectedAddress.accepts,suffixEq,Bool.and_eq_true]
    exact masks
  simp only [NamedSelectedAddress.sourceAccepts,scheduled,Functor.map,Except.map,accepted]

theorem construct_selected_address
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (geometry : geometry? reuse source before mode path rx rw relro ri wi li di sym got ss ps = true) :
    ∃ target, TypedGapInsertion.constructWithReuse reuse source before mode path = .ok target ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      ∃ actual, readPrograms target before.image.order before.image.header = .ok actual ∧
        (actual.filter (fun p => p.kind.val == 2)).map (fun p => p.address.val) =
          [rw.address.val-sourceBacking reuse source before mode path rw relro wi li] :=
  NamedSelectedAddress.construct_selected_address c (source_accepts c geometry)
end ElfDenotation.TypedGapInsertion.GeometricSourceAdmission
