import GapExpectedPrograms
import SharedLoadGeometry
namespace ElfDenotation.GapDynamicSourceMapping
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedLoadGeometry GapExpectedPrograms
private theorem apart_excludes (p : Program) (positive : 0 < width)
    (apart : p.address.val+p.fileSize.val ≤ address ∨ address+width ≤ p.address.val) :
    candidate address width p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have facts : p.kind.val = 1 ∧ p.address.val ≤ address ∧
      address+width ≤ p.address.val+p.fileSize.val := by simpa [candidate,and_assoc] using h
  omega

/-- Source table/geometry only. In particular this includes the extended RX and every foreign LOAD.
No target reader, target check or target-selected mapping is assumed. -/
theorem dynamic_mapping (ps : List Program) (rx rw relro : Program)
    (ri wi li di poolSize width : Nat)
    (selected : ps.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6) = [(rw,wi)])
    (rxAt : ps[ri]? = some rx)
    (otherRoles : ∀ p i, (p,i) ∈ ps.zipIdx → (i = di ∨ i = li) → p.kind.val ≠ 1)
    (loadSizes : ∀ p ∈ ps, p.kind.val = 1 → p.fileSize.val ≤ p.memorySize.val)
    (memoryGap : ∀ p ∈ ps, p.kind.val = 1 → 0 < p.fileSize.val →
      p.address.val+p.memorySize.val ≤ rw.address.val-width ∨ rw.address.val-width+width ≤ p.address.val)
    (poolGap : rx.address.val+rx.fileSize.val+poolSize ≤ rw.address.val-width ∨
      rw.address.val-width+width ≤ rx.address.val+rx.fileSize.val)
    (positive : 0 < width) (addressRoom : width ≤ rw.address.val)
    (rwSize : rw.fileSize.val+width < 256^8) (rxSize : rx.fileSize.val+poolSize < 256^8) :
    mapped (segments (rows rx rw relro ri wi li di poolSize width ps)) (rw.address.val-width) width =
      .ok (rw.offset.val-width) := by
  have rwMem : (rw,wi) ∈ ps.zipIdx ∧ rw.kind.val = 1 ∧ rw.flags.val = 6 := by
    have : (rw,wi) ∈ ps.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6) := by simp [selected]
    simpa [List.mem_filter,and_assoc] using this
  have rwAt := List.mk_mem_zipIdx_iff_getElem?.mp rwMem.1
  have rwDi : wi ≠ di := fun h => otherRoles rw wi rwMem.1 (Or.inl h) rwMem.2.1
  have rwLi : wi ≠ li := fun h => otherRoles rw wi rwMem.1 (Or.inr h) rwMem.2.1
  have addressWidth : rw.address.val-width < 256^8 := by
    have bound : rw.address.val < 256^8 := by simpa [wordBytes] using rw.address.isLt
    omega
  have offsetWidth : rw.offset.val-width < 256^8 := by
    have bound : rw.offset.val < 256^8 := by simpa [wordBytes] using rw.offset.isLt
    omega
  have widthWidth : width < 256^8 := by
    have bound : rw.address.val < 256^8 := by simpa [wordBytes] using rw.address.isLt
    omega
  have sameAt (p : Program) (i : Nat) (member : (p,i) ∈ ps.zipIdx) {r : Program} {j : Nat}
      (slot : ps[j]? = some r) (same : i = j) : p = r := by
    have observed := List.mk_mem_zipIdx_iff_getElem?.mp member
    rw [same,slot] at observed
    exact Option.some.inj observed.symm
  have decisions : ∀ item ∈ ps.zipIdx,
      candidate (rw.address.val-width) width
        (row rx rw relro ri wi li di poolSize width item.2 item.1) =
      (item.1.kind.val == 1 && item.1.flags.val == 6) := by
    rintro ⟨p,i⟩ member
    by_cases atRW : i = wi
    · have same := sameAt p i member rwAt atRW
      subst p
      simp [row,atRW,rwDi,rwLi,candidate,word_val,rwSize,addressWidth,rwMem.2.1,rwMem.2.2]
    have oldFalse : (p.kind.val == 1 && p.flags.val == 6) = false := by
      apply Bool.eq_false_iff.mpr
      intro accepted
      have : (p,i) ∈ ps.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6) :=
        List.mem_filter.mpr ⟨member,accepted⟩
      rw [selected] at this
      have := List.mem_singleton.mp this
      exact atRW (congrArg Prod.snd this)
    rw [oldFalse]
    by_cases atDynamic : i = di
    · simp [row,atDynamic,candidate,otherRoles p i member (Or.inl atDynamic)]
    by_cases atRelro : i = li
    · subst i
      simp [row,atDynamic,candidate,otherRoles p li member (Or.inr rfl)]
    by_cases atRX : i = ri
    · have same := sameAt p i member rxAt atRX
      subst p
      subst i
      have memberRX := List.fst_mem_of_mem_zipIdx member
      by_cases load : rx.kind.val = 1
      · have oldGap : rx.fileSize.val = 0 ∨
            rx.address.val+rx.memorySize.val ≤ rw.address.val-width ∨ rw.address.val-width+width ≤ rx.address.val := by
          by_cases empty : rx.fileSize.val = 0
          · exact Or.inl empty
          · exact Or.inr (memoryGap rx memberRX load (by omega))
        have oldSize := loadSizes rx memberRX load
        have apart : rx.address.val+(rx.fileSize.val+poolSize) ≤ rw.address.val-width ∨
            rw.address.val-width+width ≤ rx.address.val := by omega
        apply apart_excludes _ positive
        simpa [row,atDynamic,atRelro,atRW,word_val,rxSize] using apart
      · simp [row,atDynamic,atRelro,atRW,candidate,load]
    · have unchanged : row rx rw relro ri wi li di poolSize width i p = p := by
        simp [row,atDynamic,atRelro,atRW,atRX]
      rw [unchanged]
      by_cases load : p.kind.val = 1
      · by_cases empty : p.fileSize.val = 0
        · apply Bool.eq_false_iff.mpr
          intro yes
          have facts : p.address.val ≤ rw.address.val-width ∧
              rw.address.val-width+width ≤ p.address.val+p.fileSize.val := by
            simpa [candidate,load] using yes
          omega
        have oldGap := memoryGap p (List.fst_mem_of_mem_zipIdx member) load (by omega)
        have oldSize := loadSizes p (List.fst_mem_of_mem_zipIdx member) load
        apply apart_excludes p positive
        omega
      · simp [candidate,load]
  have filtered : (rows rx rw relro ri wi li di poolSize width ps).filter
      (candidate (rw.address.val-width) width) =
      [row rx rw relro ri wi li di poolSize width wi rw] := by
    unfold rows
    rw [List.filter_map]
    change (ps.zipIdx.filter (fun item => candidate (rw.address.val-width) width (row rx rw relro ri wi li di poolSize width item.2 item.1))).map _ = _
    rw [List.filter_congr decisions]
    simpa using congrArg (List.map (fun item : Program × Nat => row rx rw relro ri wi li di poolSize width item.2 item.1)) selected
  rw [mapped_offsets]
  simp [mappingOffsets,filtered,uniqueOffset,row,rwDi,rwLi,word_val,offsetWidth,addressWidth]
theorem dynamic_extent (target : Buffer) (ps : List Program) (rx rw relro : Program)
    (ri wi li di poolSize width : Nat)
    (selected : ps.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6) = [(rw,wi)])
    (rxAt : ps[ri]? = some rx)
    (otherRoles : ∀ p i, (p,i) ∈ ps.zipIdx → (i = di ∨ i = li) → p.kind.val ≠ 1)
    (loadSizes : ∀ p ∈ ps, p.kind.val = 1 → p.fileSize.val ≤ p.memorySize.val)
    (memoryGap : ∀ p ∈ ps, p.kind.val = 1 → 0 < p.fileSize.val →
      p.address.val+p.memorySize.val ≤ rw.address.val-width ∨ rw.address.val-width+width ≤ p.address.val)
    (poolGap : rx.address.val+rx.fileSize.val+poolSize ≤ rw.address.val-width ∨
      rw.address.val-width+width ≤ rx.address.val+rx.fileSize.val)
    (positive : 0 < width) (addressRoom : width ≤ rw.address.val)
    (rwSize : rw.fileSize.val+width < 256^8) (rxSize : rx.fileSize.val+poolSize < 256^8)
    (fileFits : rw.offset.val-width+width ≤ target.size) :

    ∃ extent : Extent target (rows rx rw relro ri wi li di poolSize width ps),
      mapExtent target _ (rw.address.val-width) width = .ok extent ∧
      extent.offset = rw.offset.val-width := by
  have mapping := dynamic_mapping ps rx rw relro ri wi li di poolSize width selected rxAt
    otherRoles loadSizes memoryGap poolGap positive addressRoom rwSize rxSize
  have bound : rw.address.val < 2^64 := by simpa [wordBytes] using rw.address.isLt
  let extent : Extent target (rows rx rw relro ri wi li di poolSize width ps) :=
    ⟨rw.address.val-width,rw.offset.val-width,width,by omega,mapping,fileFits⟩
  exact ⟨extent,mapExtent_complete extent,rfl⟩

/-- Emitted-PHT correspondence is separate from the source geometry above. -/
theorem emitted_extent (target : Buffer) (actual expected : List Program)
    (table : actual = expected) (extent : Extent target expected) :
    ∃ found : Extent target actual,
      mapExtent target actual extent.address extent.size = .ok found ∧
      found.offset = extent.offset := by
  subst actual
  exact ⟨extent,mapExtent_complete extent,rfl⟩
end ElfDenotation.GapDynamicSourceMapping
