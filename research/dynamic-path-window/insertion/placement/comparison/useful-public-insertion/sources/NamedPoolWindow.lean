import NamedSectionAssociation
import NamedPayloadSchedule
import PoolLoadMapping
import InteriorSupport
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open SectionVersions SharedDocument ScheduleAudit ScheduleMaterialization TypedGapInsertion UsefulConstruction GapInsertion
open RootDescriptionSignature.PoolConstruction

/-- The pool is the last write. No disjointness with earlier writes is needed for its own bytes. -/
theorem pool_bytes (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (s : ProgramSchedule source.size) (built : scheduleWithReuse reuse source before mode path = .ok s) :
    ∃ prep, preparePath before (some (mode,path)) = .ok prep ∧
      ∀ i : Fin prep.val.pool.bytes.size,
        (s.emit source).byte (rx.offset.val+rx.fileSize.val+i.val) = prep.val.pool.bytes[i.val] := by
  obtain ⟨prep,prepEq,_,_,other,_,post,rows,pool,run,_,_,suffix,_,hp,_⟩ := payload_schedule c
  cases Except.ok.inj (run.symm.trans built)
  let initial := applyAssignments (s.pht ++ post ++ rows) (fun i => source.byte i.val)
  have eq : s.emit source = eagerBuffer [pool] initial := by
    simp only [ProgramSchedule.emit,suffix,eagerBuffer_eq,applyAssignments_append,initial]
  refine ⟨prep,prepEq,?_⟩
  rw [eq]
  exact wireDemand_byte hp (by simp) (by simp) initial

/-- All old pool bytes, including duplicate and suffix string references, retain their offsets. -/
theorem copied_pool (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (s : ProgramSchedule source.size) (built : scheduleWithReuse reuse source before mode path = .ok s) :
    ∀ i : Fin before.image.dynamic.pool.size,
      (s.emit source).byte (rx.offset.val+rx.fileSize.val+i.val) =
        source.byte (before.image.dynamic.pool.offset+i.val) := by
  obtain ⟨prep,_,bytes⟩ := pool_bytes c s built
  have bound := (Bool.and_eq_true_iff.mp c.poolPrefixBounds).1
  have size := prep.property.pool_size
  change prep.val.pool.bytes.size = requestedPoolSize before mode path at size
  intro i
  have hi : i.val < prep.val.pool.bytes.size := by
    rw [size]; exact lt_of_lt_of_le i.isLt (of_decide_eq_true bound)
  have same := List.all_eq_true.mp c.poolPrefix i.val (List.mem_range.mpr i.isLt)
  rw [← prep.property.poolBytes] at same
  exact (bytes ⟨i.val,hi⟩).trans (by simpa only [getElem!_pos (c := prep.val.pool.bytes) (i := i.val) hi,beq_iff_eq] using same)

private theorem path_terminal (before : DirectBoundary.Boundary source) (mode : RequestedEffects.PathMode) (path : Text) :
    (pathPoolPlan before (DynamicView.capturedView before) (some (mode,path))).bytes.back? = some 0 := by
  change (constructPool _ 0 before.image.dynamic.pool.size [path] (fun _ => none)).bytes.back? = _
  simp [constructPool,appendPlan]

theorem association_resources (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (s : ProgramSchedule source.size) (built : scheduleWithReuse true source before mode path = .ok s)
    (fileWord : source.size ≤ 2^64) :
    let b := sourceBacking true source before mode path rw relro wi li
    AssociationResources source s ⟨rw.offset.val-b,rw.address.val-b,requestedDynamicSize before mode path,0⟩
      ⟨rx.offset.val+rx.fileSize.val,rx.address.val+rx.fileSize.val,requestedPoolSize before mode path,0⟩ := by
  intro b
  obtain ⟨prep,_,bytes⟩ := pool_bytes c s built
  have sz := prep.property.pool_size
  change prep.val.pool.bytes.size = requestedPoolSize before mode path at sz
  have term := path_terminal before mode path
  rw [← prep.property.poolBytes,Array.back?_eq_getElem?] at term
  obtain ⟨lastBound,lastByte⟩ := getElem?_eq_some_iff.mp term
  have nonempty : 0 < prep.val.pool.bytes.size := by omega
  have terminal := (bytes ⟨_,lastBound⟩).trans lastByte
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,po,ps,hpos,_,_,zero,_⟩ := source_associated_facts before
  rw [po] at zero
  rw [ps] at hpos
  have first := copied_pool c s built ⟨0,hpos⟩
  simp only [Nat.add_zero] at first
  have region := (Bool.and_eq_true_iff.mp c.gaps).2
  have affine := c.affine
  simp only [Bool.and_eq_true,decide_eq_true_eq] at affine
  have dyfit := dynamic_fits_source affine.1.1.1.1.1.2 AlignedBacking.interior_bound region
  have psfit := PoolLoadMapping.pool_fits c
  have dsize : requestedDynamicSize before mode path < 2^64 :=
    (c.scalarResources (before.image.header.phoff.val+56*di+32,requestedDynamicSize before mode path)
      (by simp [patchesWithBacking])).1
  refine ⟨by have h := rw.address.isLt; change rw.address.val < 2^64 at h; change rw.address.val-b < 2^64; omega,
    c.poolAddressWidth,dsize,c.poolSizeWidth,?_,by simpa [← sz] using nonempty,dyfit,psfit,
    le_trans dyfit fileWord,le_trans psfit fileWord,?_,?_,?_⟩
  · simp [requestedDynamicSize]
  · simp [requestedDynamicSize]
  · exact (emit_wordAt ..).symm.trans (first.trans zero)
  · rw [← emit_wordAt]
    change (s.emit source).byte (rx.offset.val+rx.fileSize.val+requestedPoolSize before mode path-1) = 0
    rw [← sz]
    change (s.emit source).byte (rx.offset.val + rx.fileSize.val + (prep.val.pool.bytes.size - 1)) = 0 at terminal
    rw [show rx.offset.val+rx.fileSize.val+prep.val.pool.bytes.size-1 = rx.offset.val+rx.fileSize.val+(prep.val.pool.bytes.size-1) by omega]
    exact terminal
end ElfDenotation.NamedSectionTable
