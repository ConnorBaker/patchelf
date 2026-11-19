import GapExpectedPrograms
import MappedGrowth
import TLSMapping
import GapSourceGeometry
namespace ElfDenotation.GapOldExtentMapping
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedLoadGeometry
open GapExpectedPrograms GapInsertion MappedGrowth

/-- Old positive mapped queries miss both source-qualified growth regions. -/
theorem old_mapping (extent : Extent source ps) (positive : 0 < extent.size)
    (rx rw relro : Program) (ri wi li di poolSize dynSize : Nat)
    (rxAt : ps[ri]? = some rx) (rwAt : ps[wi]? = some rw)
    (otherRoles : ∀ p i, (p,i) ∈ ps.zipIdx → (i = di ∨ i = li) → p.kind.val ≠ 1)
    (loadSizes : ∀ p ∈ ps, p.kind.val = 1 → p.fileSize.val ≤ p.memorySize.val)
    (memoryWindows : ps.all (fun p => p.kind.val != 1 ||
      (apart (rx.address.val+rx.fileSize.val) poolSize p.address.val p.memorySize.val &&
       apart (rw.address.val-dynSize) dynSize p.address.val p.memorySize.val)) = true)
    (addressRoom : dynSize ≤ rw.address.val) (offsetRoom : dynSize ≤ rw.offset.val)
    (rwSize : rw.fileSize.val+dynSize < 256^8) (rxSize : rx.fileSize.val+poolSize < 256^8) :
    ElfDenotation.mapped (segments (rows rx rw relro ri wi li di poolSize dynSize ps))
      extent.address extent.size = .ok extent.offset := by
  obtain ⟨owner,selected,offsetEq⟩ := TLSMapping.extent_selected extent
  have ownerMem : owner ∈ ps.filter (candidate extent.address extent.size) := by rw [selected]; simp
  obtain ⟨member,facts⟩ := List.mem_filter.mp ownerMem
  have sourceFacts : owner.kind.val = 1 ∧ owner.address.val ≤ extent.address ∧
      extent.address+extent.size ≤ owner.address.val+owner.fileSize.val := by
    simpa [candidate,and_assoc] using facts
  have fileMemory := loadSizes owner member sourceFacts.1
  have gaps : apart (rx.address.val+rx.fileSize.val) poolSize owner.address.val owner.memorySize.val = true ∧
      apart (rw.address.val-dynSize) dynSize owner.address.val owner.memorySize.val = true := by
    simpa [sourceFacts.1] using List.all_eq_true.mp memoryWindows owner member
  simp only [apart,decide_eq_true_eq] at gaps
  have addressWidth : rw.address.val-dynSize < 256^8 := by
    have bound : rw.address.val < 256^8 := by simpa [wordBytes] using rw.address.isLt
    omega
  have offsetWidth : rw.offset.val-dynSize < 256^8 := by
    have bound : rw.offset.val < 256^8 := by simpa [wordBytes] using rw.offset.isLt
    omega
  have sameAt (p : Program) (i : Nat) (member : (p,i) ∈ ps.zipIdx) {r : Program} {j : Nat}
      (slot : ps[j]? = some r) (same : i = j) : p = r := by
    have observed := List.mk_mem_zipIdx_iff_getElem?.mp member
    rw [same,slot] at observed
    exact Option.some.inj observed.symm
  have pair (p : Program) (i : Nat) (member : (p,i) ∈ ps.zipIdx) :
      (row rx rw relro ri wi li di poolSize dynSize i p).kind = p.kind ∧
      (p.kind.val = 1 → Extension p (row rx rw relro ri wi li di poolSize dynSize i p) ∧
        missesGrowth p (row rx rw relro ri wi li di poolSize dynSize i p) extent.address extent.size) := by
    constructor
    · unfold row
      split_ifs <;> rfl
    · intro load
      have notDynamic : i ≠ di := fun same => otherRoles p i member (Or.inl same) load
      have notRelro : i ≠ li := fun same => otherRoles p i member (Or.inr same) load
      by_cases atRW : i = wi
      · have same := sameAt p i member rwAt atRW
        subst p
        subst i
        simp only [row,beq_iff_eq,notDynamic,notRelro,↓reduceIte]
        constructor
        · refine ⟨?_,?_,?_⟩ <;> simp only [word_val _ addressWidth,word_val _ offsetWidth,word_val _ rwSize] <;> omega
        · simp only [missesGrowth,word_val _ addressWidth,word_val _ rwSize]
          constructor
          · by_cases empty : dynSize = 0
            · exact Or.inl (by omega)
            · apply Or.inr
              by_cases before : extent.address+extent.size ≤ rw.address.val-dynSize
              · exact Or.inl ⟨before,by omega⟩
              · exact Or.inr (by omega)
          · exact Or.inl (by omega)
      · by_cases atRX : i = ri
        · have same := sameAt p i member rxAt atRX
          subst p
          subst i
          simp only [row,beq_iff_eq,notDynamic,notRelro,atRW,↓reduceIte]
          constructor
          · refine ⟨?_,?_,?_⟩ <;> simp only [word_val _ rxSize] <;> omega
          · simp only [missesGrowth,word_val _ rxSize]
            refine ⟨Or.inl trivial,?_⟩
            by_cases empty : poolSize = 0
            · exact Or.inl (by omega)
            · apply Or.inr
              by_cases before : extent.address+extent.size ≤ rx.address.val+rx.fileSize.val
              · exact Or.inl before
              · exact Or.inr ⟨by omega,by omega⟩
        · simp only [row,beq_iff_eq,notDynamic,notRelro,atRW,atRX,↓reduceIte]
          exact ⟨⟨by omega,by omega,by omega⟩,Or.inl rfl,Or.inl rfl⟩
  have extensions : List.Forall₂ (fun p q => q.kind = p.kind ∧
      (p.kind.val = 1 → Extension p q ∧ missesGrowth p q extent.address extent.size))
      ps (rows rx rw relro ri wi li di poolSize dynSize ps) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [rows],?_⟩
    intro i hi hj
    simp only [List.get_eq_getElem,rows,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    apply pair
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  rw [MappedGrowth.mapped ps _ extensions]
  exact extent.mapping

variable (h : SourceConditions source before mode path rx rw relro dyn ri wi li di sym got ss ps)
include h

theorem source_old_mapping (extent : Extent source before.image.programs) (positive : 0 < extent.size) :
    ElfDenotation.mapped (segments (rows rx rw relro ri wi li di
      (requestedPoolSize before mode path) (requestedDynamicSize before mode path) before.image.programs))
      extent.address extent.size = .ok extent.offset :=
  old_mapping extent positive rx rw relro ri wi li di _ _
    (GapSourceGeometry.rxAt h) (GapSourceGeometry.rwAt h) (GapSourceGeometry.otherRoles h)
    (GapSourceGeometry.source_load_sizes before) h.memoryWindows
    (GapSourceGeometry.addressRoom h) (GapSourceGeometry.offsetRoom h)
    (GapSourceGeometry.rwSize h) (GapSourceGeometry.rxSize h)

/-- The actual constructor retains a positive elected payload at its old mapped offset
in the source-derived program model. Identifying that model with emitted PHT reads is separate. -/
theorem construct_old_extent (extent : Extent source before.image.programs)
    (positive : 0 < extent.size)
    (accepted : scalarCompatible source before.image.order
      (patches before.image rx rw relro ri wi li di sym got ss ps
        (rx.offset.val+rx.fileSize.val) (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
        (rw.offset.val-requestedDynamicSize before mode path) (rw.address.val-requestedDynamicSize before mode path)
        (requestedDynamicSize before mode path)) extent.offset extent.size = true) :
    ∃ target, construct source before mode path = .ok target ∧
      ∃ fresh : Extent target (rows rx rw relro ri wi li di (requestedPoolSize before mode path)
          (requestedDynamicSize before mode path) before.image.programs),
        fresh.address = extent.address ∧ fresh.offset = extent.offset ∧ fresh.size = extent.size ∧
        mapExtent target _ extent.address extent.size = .ok fresh ∧ extentBytes fresh = extentBytes extent := by
  obtain ⟨target,built,size,_⟩ := construct_payload h
  obtain ⟨target',built',bytes⟩ := construct_extent h extent accepted
  have same : target' = target := Except.ok.inj (built'.symm.trans built)
  subst target'
  let fresh : Extent target (rows rx rw relro ri wi li di (requestedPoolSize before mode path)
      (requestedDynamicSize before mode path) before.image.programs) :=
    ⟨extent.address,extent.offset,extent.size,extent.noWrap,source_old_mapping h extent positive,
      by rw [size]; exact extent.fits⟩
  refine ⟨target,built,fresh,rfl,rfl,rfl,mapExtent_complete fresh,?_⟩
  apply congrArg ElfDenotation.toByteArray
  funext i
  change Fin extent.size at i
  have sourceFit : extent.offset+i.val < source.size := by have := extent.fits; have := i.isLt; omega
  have targetFit : extent.offset+i.val < target.size := by omega
  have eq := bytes i
  simpa only [Buffer.byte,dite_eq_left sourceFit,dite_eq_left targetFit,Field.getBytes,Field.index,fresh] using eq

end ElfDenotation.GapOldExtentMapping
