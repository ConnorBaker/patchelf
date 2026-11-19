import SourceSpanMapping
import FamilySelectionLaws
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec NameOnly.RuntimeCore GapLoadGeometry GapLoadDesired SharedLoadGeometry GapInsertion

def remainingWindows (ps : List Program) (address : Nat) :=
  (ps.filter (candidate address 16)).map fun p => p.fileSize.val-(address-p.address.val)

private theorem remaining_eq (address : Nat) (rwFits : rw.fileSize.val+backing < 256^8)
    (rxFits : rx.fileSize.val+poolSize < 256^8)
    (shape : List.Forall₂ (LoadShape rw rx wi ri backing poolSize) items actual) :
    remainingWindows actual address =
      remainingWindows (items.map (loadDesired rw rx wi ri backing poolSize)) address := by
  induction shape with
  | nil => rfl
  | @cons old new _ _ fields _ ih =>
    let wanted := loadDesired rw rx wi ri backing poolSize old
    have kind : wanted.kind = old.1.kind := loadDesired_kind
    change remainingWindows (new::_) address = remainingWindows (wanted::_) address
    by_cases load : old.1.kind.val = 1
    · have fresh := fields.2 load
      have values := loadDesired_mapping_fields (wi := wi) (ri := ri) load rwFits rxFits
      have a : new.address.val = wanted.address.val := fresh.1.trans values.1.symm
      have f : new.fileSize.val = wanted.fileSize.val := fresh.2.2.trans values.2.2.symm
      have test : candidate address 16 new = candidate address 16 wanted := by simp only [candidate,fields.1,kind,a,f]
      simp only [remainingWindows,List.filter_cons,test]
      split
      · simp only [List.map_cons,a,f]
        exact congrArg (List.cons _) ih
      · exact ih
    · have misses : candidate address 16 new = false ∧ candidate address 16 wanted = false := by
        simp [candidate,fields.1,kind,load]
      simpa only [remainingWindows,List.filter_cons,misses.1,misses.2,Bool.false_eq_true,↓reduceIte] using ih

/-- A conservative source placement profile for a version reader which measures its
window from the selected LOAD's remaining file bytes. Counts preserve occurrences. -/
structure SourceVersionSpan (ps : List Program) (rw rx : Program) (wi ri backing poolSize address off width fileSize : Nat) : Prop where
  remaining : remainingWindows (ps.zipIdx.map (loadDesired rw rx wi ri backing poolSize)) address = [width]
  initial : sourceOffsets ps rw rx wi ri backing poolSize address 16 = [off]
  full : sourceOffsets ps rw rx wi ri backing poolSize address width = [off]
  headFits : 16 ≤ width
  addressFits : address+width ≤ 2^64
  offsetFits : off+width ≤ 2^64
  fileFits : off+width ≤ fileSize

theorem runtimeWindow_source (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (shape : List.Forall₂ (LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx actual)
    (sizeEq : target.size = source.size)
    (span : SourceVersionSpan before.image.programs rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path) address off width source.size) :
    OwnerCatalogue.runtimeWindow target actual address = .ok ⟨off,width⟩ := by
  let backing := sourceBacking true source before mode path rw relro wi li
  have rF : rw.fileSize.val+backing < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*wi+32,_) (by simp [patchesWithBacking,backing])).1
  have xF : rx.fileSize.val+requestedPoolSize before mode path < 256^8 :=
    (c.scalarResources (before.image.header.phoff.val+56*ri+32,_) (by simp [patchesWithBacking])).1
  have owners := (remaining_eq address rF xF shape).trans span.remaining
  have headFits := span.headFits
  obtain ⟨first,initial,firstOff⟩ := map_source_span c shape sizeEq span.initial
    (by have := span.addressFits; omega) (by have := span.fileFits; omega)
  obtain ⟨last,full,lastOff⟩ := map_source_span c shape sizeEq span.full span.addressFits span.fileFits
  unfold remainingWindows at owners
  obtain ⟨row,rows,remaining⟩ : ∃ row, actual.filter (candidate address 16) = [row] ∧
      row.fileSize.val-(address-row.address.val)=width := by
    cases h : actual.filter (candidate address 16) with
    | nil => simp [h] at owners
    | cons row tl =>
      cases tl with
      | nil => exact ⟨row,rfl,by simpa only [h,List.map_cons,List.map_nil,List.cons.injEq,and_true] using owners⟩
      | cons x xs => simp [h] at owners
  unfold candidate at rows
  unfold OwnerCatalogue.runtimeWindow
  simp only [initial,Bind.bind,Except.bind,rows,Pure.pure,Except.pure,remaining,full,lastOff,firstOff,
    beq_self_eq_true,span.offsetFits,decide_true,Bool.and_self,require,ite_true]
end ElfDenotation.TypedGapInsertion
