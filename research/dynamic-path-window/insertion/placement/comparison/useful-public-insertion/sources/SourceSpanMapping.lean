import TypedActionGeometry
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec NameOnly.RuntimeCore GapLoadGeometry GapLoadDesired SharedLoadGeometry GapInsertion

/-- Candidate occurrences, including coincident offsets, projected solely from the original
table and requested RX/RW size changes. This never reads the emitted file. -/
def sourceOffsets (ps : List Program) (rw rx : Program) (wi ri backing poolSize address size : Nat) :=
  mappingOffsets (ps.zipIdx.map (loadDesired rw rx wi ri backing poolSize)) address size

private theorem offsets_eq (address size : Nat) (rwFits : rw.fileSize.val+backing < 256^8)
    (rxFits : rx.fileSize.val+poolSize < 256^8)
    (shape : List.Forall₂ (LoadShape rw rx wi ri backing poolSize) items actual) :
    mappingOffsets actual address size =
      mappingOffsets (items.map (loadDesired rw rx wi ri backing poolSize)) address size := by
  induction shape with
  | nil => rfl
  | @cons old new _ _ fields _ ih =>
    let wanted := loadDesired rw rx wi ri backing poolSize old
    have kind : wanted.kind = old.1.kind := loadDesired_kind
    change mappingOffsets (new::_) address size = mappingOffsets (wanted::_) address size
    by_cases load : old.1.kind.val = 1
    · have fresh := fields.2 load
      have values := loadDesired_mapping_fields (wi := wi) (ri := ri) load rwFits rxFits
      have a : new.address.val = wanted.address.val := fresh.1.trans values.1.symm
      have o : new.offset.val = wanted.offset.val := fresh.2.1.trans values.2.1.symm
      have f : new.fileSize.val = wanted.fileSize.val := fresh.2.2.trans values.2.2.symm
      have test : candidate address size new = candidate address size wanted := by simp only [candidate,fields.1,kind,a,f]
      simp only [mappingOffsets,List.filter_cons,test]
      split
      · simp only [List.map_cons,a,o]
        exact congrArg (List.cons _) ih
      · exact ih
    · have misses : candidate address size new = false ∧ candidate address size wanted = false := by
        simp [candidate,fields.1,kind,load]
      simpa only [mappingOffsets,List.filter_cons,misses.1,misses.2,Bool.false_eq_true,↓reduceIte] using ih

theorem map_source_span (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (shape : List.Forall₂ (LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx actual)
    (sizeEq : target.size = source.size)
    (owner : sourceOffsets before.image.programs rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path) address width = [off])
    (noWrap : address+width ≤ 2^64) (fits : off+width ≤ source.size) :
    ∃ e : Extent target actual, mapExtent target actual address width = .ok e ∧ e.offset = off := by
  let backing := sourceBacking true source before mode path rw relro wi li
  have rF : rw.fileSize.val+backing < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*wi+32,_) (by simp [patchesWithBacking,backing])).1
  have xF : rx.fileSize.val+requestedPoolSize before mode path < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*ri+32,_) (by simp [patchesWithBacking])).1
  have mapped' : mapped (segments actual) address width = .ok off := by
    unfold sourceOffsets at owner
    rw [mapped_offsets,offsets_eq address width rF xF shape,owner]
    rfl
  let e : Extent target actual := ⟨address,off,width,noWrap,mapped',sizeEq ▸ fits⟩
  exact ⟨e,mapExtent_complete e,rfl⟩
end ElfDenotation.TypedGapInsertion
