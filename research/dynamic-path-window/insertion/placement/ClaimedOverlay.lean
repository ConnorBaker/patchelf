import ScalarScheduleMeaning
import InteriorSupport
import GapInsertionSuccess

namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction

def sourceFields (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) (rx rw relro : Program)
    (ri wi li di sym got ss ps : Nat) :=
  let backing := sourceBacking reuse source before mode path rw relro wi li
  patchesWithBacking before.image rx rw relro ri wi li di sym got ss ps
    (rx.offset.val+rx.fileSize.val) (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
    (rw.offset.val-backing) (rw.address.val-backing) (requestedDynamicSize before mode path) backing

/-- The structural part of the emitted file is interpreted directly from the ordered
source scalar edits. New pool/table bytes never shadow these source claims. -/
theorem construct_claimed_overlay
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    ∃ target, constructWithReuse reuse source before mode path = .ok target ∧ target.size = source.size ∧
      ∀ point, point < source.size → claimedFileByte before.image point →
        target.byte point = scalarOverlay before.image.order
          (sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps) source.byte point := by
  obtain ⟨prep,_,component,_,fields,hf,rows,hr,pool,hp,built,sameSize⟩ := construct_schedule reuse c
  have pSize := prep.property.pool_size
  change prep.val.pool.bytes.size = requestedPoolSize before mode path at pSize
  have dSize : (prep.val.dynamicPlans.length+1)*16 = requestedDynamicSize before mode path := by
    rw [prep.property.count]; rfl
  rw [pSize,dSize] at hf
  refine ⟨_,built,sameSize,?_⟩
  intro point inside claim
  have enough : requestedDynamicSize before mode path-sourceBacking reuse source before mode path rw relro wi li ≤
      prefixSlack source before.image rw relro wi li (requestedDynamicSize before mode path) := by
    cases reuse
    · simp [sourceBacking,backingFor]
    · exact AlignedBacking.interior_bound
  have room := c.affine
  simp only [Bool.and_eq_true,decide_eq_true_eq] at room
  have gaps := c.gaps
  simp only [Bool.and_eq_true] at gaps
  apply scalar_schedule_overlay source before.image.order _ fields rows pool _ _
    c.scalarResources hf hr hp inside
  · have outside := dynamic_excludes_claims (by tauto) enough gaps.2 claim
    simpa only [component.wireRows_length,show rowSize (dynamic .elf64) = 16 from rfl,dSize] using outside
  · simpa only [pSize] using gap_excludes_claims gaps.1 claim

/-- Reuse an actual successful source read, including its access trace. A claimed
byte is eligible even if several scalar repairs touch it and their final value agrees. -/
theorem construct_replay (reader : GrowRead α)
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (read : (reader.run source).value = .ok value)
    (claimed : ∀ i ∈ (reader.run source).support, claimedFileByte before.image i)
    (kept : ∀ i ∈ (reader.run source).support,
      scalarOverlay before.image.order (sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps)
        source.byte i = source.byte i) :
    ∃ target, constructWithReuse reuse source before mode path = .ok target ∧
      reader.run target = reader.run source := by
  obtain ⟨target,built,size,frame⟩ := construct_claimed_overlay c
  exact ⟨target,built,reader.replay source target value read (by omega)
    (fun i hi => ((frame i (reader.bounded source i hi) (claimed i hi)).trans (kept i hi)).symm)⟩

end ElfDenotation.GapInsertion
