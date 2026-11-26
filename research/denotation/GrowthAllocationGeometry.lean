import GrowthAllocationLaws
import GrowthMappedLaws

namespace ElfDenotation.Growth

/-- Rounding in the admitted page profile never moves an endpoint backwards. -/
theorem alignUp_ge (value alignment : Nat) (positive : 0 < alignment) :
    value ≤ alignUp value alignment := by
  have remainder := Nat.mod_lt (value+alignment-1) positive
  have division := Nat.div_add_mod (value+alignment-1) alignment
  unfold alignUp
  rw [Nat.mul_comm alignment] at division
  omega

theorem placement_source (file : Buffer) (p : Plan file) :
    p.placement.load = p.source.values.segments[p.source.lastLoadIndex] := rfl

theorem placement_offset_ge (file : Buffer) (p : Plan file) :
    file.size ≤ p.placement.fileOffset file := by
  unfold Placement.fileOffset
  omega

theorem placement_load_offset_le (file : Buffer) (p : Plan file) :
    p.placement.load.fileOffset ≤ p.placement.fileOffset file := by
  have bound := p.admitted.loadFileBound
  change p.placement.load.fileOffset+p.placement.load.fileSize ≤ file.size at bound
  have grows := placement_offset_ge file p
  omega

theorem placement_address_ge (file : Buffer) (p : Plan file) :
    p.placement.load.virtualAddress ≤ p.placement.address file := by
  unfold Placement.address
  omega

theorem placement_end (file : Buffer) (p : Plan file) :
    p.placement.address file + poolSize p.source p.request =
      p.placement.load.virtualAddress + p.placement.loadSize file p.source p.request := by
  have bound := placement_load_offset_le file p
  unfold Placement.address Placement.loadSize
  omega

theorem pool_positive (file : Buffer) (p : Plan file) : 0 < poolSize p.source p.request := by
  unfold poolSize
  omega

/-- The fresh logical pool is beyond every old LOAD's full virtual extent,
not merely beyond its starting address. This follows from the named page
admission rather than an unchecked ELF well-formedness assumption. -/
theorem old_load_end_le_pool (file : Buffer) (p : Plan file) (i : Fin p.source.layout.segments.size)
    (load : p.source.values.segments[i].kind = 1) :
    p.source.values.segments[i].virtualAddress + p.source.values.segments[i].memorySize ≤
      p.placement.address file := by
  have member : p.source.values.segments[i] ∈ p.source.segments.toList := by
    simp [Allocation.segments]
  have fresh := p.admitted.freshPages _ member load
  exact (alignUp_ge _ 4096 (by decide)).trans fresh

/-- The chosen row covers the entire new pool after its two sizes change. -/
theorem grown_selected_covers (file : Buffer) (p : Plan file) :
    let s := (grownSegments file p)[p.source.lastLoadIndex]
    s.kind = 1 ∧ s.virtualAddress ≤ p.placement.address file ∧
      p.placement.address file + poolSize p.source p.request ≤ s.virtualAddress+s.fileSize := by
  have kind := p.admitted.loadKind
  change p.placement.load.kind = 1 at kind
  have address := placement_address_ge file p
  have endpoint := placement_end file p
  simpa [grownSegments,grownSegment,placement_source] using
    (show p.placement.load.kind = 1 ∧
      p.placement.load.virtualAddress ≤ p.placement.address file ∧
      p.placement.address file+poolSize p.source p.request ≤
        p.placement.load.virtualAddress+p.placement.loadSize file p.source p.request
      from ⟨kind,address,endpoint.le⟩)

/-- No unchanged LOAD can cover even the positive new pool. Bounds here are
source validator consequences, not assumptions about the emitted ELF. -/
theorem grown_other_not_covers (file : Buffer) (p : Plan file)
    (bounds : ∀ i : Fin p.source.layout.segments.size,
      p.source.values.segments[i].fileSize ≤ p.source.values.segments[i].memorySize)
    (i : Fin p.source.layout.segments.size) (different : i ≠ p.source.lastLoadIndex) :
    ¬ ((grownSegments file p)[i].kind = 1 ∧
      (grownSegments file p)[i].virtualAddress ≤ p.placement.address file ∧
      p.placement.address file+poolSize p.source p.request ≤
        (grownSegments file p)[i].virtualAddress+(grownSegments file p)[i].fileSize) := by
  have row : (grownSegments file p)[i] = p.source.values.segments[i] := by
    simp [grownSegments,different]
  rw [row]
  intro ⟨kind,_,covers⟩
  have endBound := old_load_end_le_pool file p i kind
  have sizeBound := bounds i
  have positive := pool_positive file p
  omega

theorem grown_pool_mapped (file : Buffer) (p : Plan file)
    (bounds : ∀ i : Fin p.source.layout.segments.size,
      p.source.values.segments[i].fileSize ≤ p.source.values.segments[i].memorySize) :
    mapped (grownSegments file p).toArray (p.placement.address file)
      (poolSize p.source p.request) = .ok (p.placement.fileOffset file) := by
  have selected := grown_selected_covers file p
  have chosen : mappedCandidate (p.placement.address file) (poolSize p.source p.request)
      (grownSegments file p)[p.source.lastLoadIndex] = true := by
    simpa [mappedCandidate,and_assoc] using selected
  let index : Fin (grownSegments file p).toArray.size :=
    ⟨p.source.lastLoadIndex.val,by simp⟩
  have unique := mapped_singleton (grownSegments file p).toArray
    (p.placement.address file) (poolSize p.source p.request) index
    (by simpa [index] using chosen)
    (by
      intro j different
      let oldIndex : Fin p.source.layout.segments.size := ⟨j.val,by simpa using j.isLt⟩
      have other := grown_other_not_covers file p bounds oldIndex
        (by intro same; apply different; apply Fin.ext; change j.val = p.source.lastLoadIndex.val; exact congrArg Fin.val same)
      simpa [mappedCandidate,and_assoc,oldIndex] using other)
  have offsetBound := placement_load_offset_le file p
  have answer : (grownSegments file p)[p.source.lastLoadIndex].fileOffset +
      (p.placement.address file-(grownSegments file p)[p.source.lastLoadIndex].virtualAddress) =
        p.placement.fileOffset file := by
    simp [grownSegments,grownSegment]
    unfold Placement.address
    omega
  have result : mapped (grownSegments file p).toArray (p.placement.address file)
      (poolSize p.source p.request) =
      .ok ((grownSegments file p)[p.source.lastLoadIndex].fileOffset+
        (p.placement.address file-(grownSegments file p)[p.source.lastLoadIndex].virtualAddress)) := by
    simpa [index] using unique
  rwa [answer] at result

def poolSectionCandidate (address offset size : Nat) (sec : Section) : Bool :=
  sec.kind == 3 && sec.address == address && sec.fileOffset == offset && sec.size ≥ size

theorem grown_section_selected (file : Buffer) (p : Plan file) :
    poolSectionCandidate (p.placement.address file) (p.placement.fileOffset file)
      (poolSize p.source p.request) (grownSections file p)[p.source.values.dynstrSection] = true := by
  have selected := p.source.values.sectionMatches
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at selected
  simpa [poolSectionCandidate,grownSections,grownSection] using selected.1.1.1

theorem grown_section_other (file : Buffer) (p : Plan file)
    (bounds : ∀ i : Fin p.source.layout.sections.size,
      p.source.values.sections[i].kind ≠ 8 →
      p.source.values.sections[i].fileOffset+p.source.values.sections[i].size ≤ file.size)
    (i : Fin p.source.layout.sections.size) (different : i ≠ p.source.values.dynstrSection) :
    poolSectionCandidate (p.placement.address file) (p.placement.fileOffset file)
      (poolSize p.source p.request) (grownSections file p)[i] = false := by
  have row : (grownSections file p)[i] = p.source.values.sections[i] := by
    simp [grownSections,different]
  rw [row]
  apply Bool.eq_false_iff.mpr
  intro selected
  simp only [poolSectionCandidate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at selected
  have bound := bounds i (by omega)
  have offset := placement_offset_ge file p
  have positive := pool_positive file p
  omega

/-- The same selected-section computation finds exactly the new dynstr row.
This is derived from original physical section bounds, not output validity. -/
theorem grown_section_unique (file : Buffer) (p : Plan file)
    (bounds : ∀ i : Fin p.source.layout.sections.size,
      p.source.values.sections[i].kind ≠ 8 →
      p.source.values.sections[i].fileOffset+p.source.values.sections[i].size ≤ file.size) :
    (List.finRange p.source.layout.sections.size).filter (fun i =>
      poolSectionCandidate (p.placement.address file) (p.placement.fileOffset file)
        (poolSize p.source p.request) (grownSections file p)[i]) = [p.source.values.dynstrSection] := by
  have unique := list_filter_singleton_index (List.finRange p.source.layout.sections.size)
    (fun i => poolSectionCandidate (p.placement.address file) (p.placement.fileOffset file)
      (poolSize p.source p.request) (grownSections file p)[i])
    ⟨p.source.values.dynstrSection.val,by simp⟩
    (by simpa using grown_section_selected file p)
    (by
      intro j different
      let index : Fin p.source.layout.sections.size := ⟨j.val,by simpa using j.isLt⟩
      have other := grown_section_other file p bounds index
        (by intro same; apply different; apply Fin.ext; change j.val = p.source.values.dynstrSection.val; exact congrArg Fin.val same)
      simpa [index] using other)
  simpa using unique

theorem mapped_success_candidate (segments : Array Segment) (address width offset : Nat)
    (success : mapped segments address width = .ok offset) :
    ∃ s ∈ segments, mappedCandidate address width s = true := by
  by_contra absent
  have empty : segments.filter (mappedCandidate address width) = #[] := by
    apply Array.filter_eq_empty_iff.mpr
    intro s member
    cases decision : mappedCandidate address width s with
    | false => simp
    | true => exact False.elim (absent ⟨s,member,decision⟩)
  rw [mapped_projection,empty] at success
  simp at success

/-- Any original uniquely mapped range ends no later than the chosen old
LOAD end. The claim uses actual source mapping and checked original sizes. -/
theorem old_mapped_end (file : Buffer) (p : Plan file) (address width offset : Nat)
    (success : mapped p.source.segments address width = .ok offset)
    (bounds : ∀ i : Fin p.source.layout.segments.size,
      p.source.values.segments[i].fileSize ≤ p.source.values.segments[i].memorySize) :
    address+width ≤ p.placement.load.virtualAddress+p.placement.load.fileSize := by
  obtain ⟨s,member,candidate⟩ := mapped_success_candidate _ _ _ _ success
  have facts : (s.kind = 1 ∧ s.virtualAddress ≤ address) ∧
      address+width ≤ s.virtualAddress+s.fileSize := by
    simpa [mappedCandidate] using candidate
  have memberList : s ∈ p.source.segments.toList := by simpa using member
  have maximal := p.admitted.maximalEnd s memberList facts.1.1
  have fileSize : s.fileSize ≤ s.memorySize := by
    obtain ⟨i,inside,same⟩ := Array.getElem_of_mem member
    have rowBound := bounds ⟨i,by simpa [Allocation.segments] using inside⟩
    let index : Fin p.source.layout.segments.size := ⟨i,by simpa [Allocation.segments] using inside⟩
    have row : p.source.values.segments[index] = s := by
      change p.source.segments[i] = s
      exact same
    change p.source.values.segments[index].fileSize ≤ p.source.values.segments[index].memorySize at rowBound
    rwa [row] at rowBound
  have noBSS := p.admitted.noBSS
  change p.placement.load.fileSize = p.placement.load.memorySize at noBSS
  change s.virtualAddress+s.memorySize ≤
    p.placement.load.virtualAddress+p.placement.load.memorySize at maximal
  omega

theorem grown_mapped_preserved (file : Buffer) (p : Plan file) (address width offset : Nat)
    (success : mapped p.source.segments address width = .ok offset)
    (bounds : ∀ i : Fin p.source.layout.segments.size,
      p.source.values.segments[i].fileSize ≤ p.source.values.segments[i].memorySize) :
    mapped (grownSegments file p).toArray address width = .ok offset := by
  have rangeEnd := old_mapped_end file p address width offset success bounds
  have oldPoolEnd := old_load_end_le_pool file p p.source.lastLoadIndex
    (by change p.placement.load.kind = 1; exact p.admitted.loadKind)
  have endpoint := placement_end file p
  have sizeGrows : p.placement.load.fileSize ≤ p.placement.loadSize file p.source p.request := by
    have oldSizes := p.admitted.noBSS
    change p.placement.load.fileSize = p.placement.load.memorySize at oldSizes
    change p.placement.load.virtualAddress+p.placement.load.memorySize ≤
      p.placement.address file at oldPoolEnd
    omega
  have equal := mapped_eq_of_pointwise p.source.segments (grownSegments file p).toArray
    address width (by simp [Allocation.segments])
    (by
      intro j
      let i : Fin p.source.layout.segments.size := ⟨j.val,by simpa [Allocation.segments] using j.isLt⟩
      change mappedCandidate address width p.source.values.segments[i] =
        mappedCandidate address width (grownSegments file p)[i]
      by_cases selected : i = p.source.lastLoadIndex
      · rw [selected]
        have oldUpper : address+width ≤ p.placement.load.virtualAddress+p.placement.load.fileSize := rangeEnd
        have newUpper : address+width ≤ p.placement.load.virtualAddress+
            p.placement.loadSize file p.source p.request := by omega
        simp [mappedCandidate,grownSegments,grownSegment,← placement_source file p,oldUpper,newUpper]
        rfl
      · simp [grownSegments,selected])
    (by
      intro j
      let i : Fin p.source.layout.segments.size := ⟨j.val,by simpa [Allocation.segments] using j.isLt⟩
      change p.source.values.segments[i].fileOffset+(address-p.source.values.segments[i].virtualAddress) =
        (grownSegments file p)[i].fileOffset+(address-(grownSegments file p)[i].virtualAddress)
      by_cases selected : i = p.source.lastLoadIndex
      · rw [selected]; simp [grownSegments,grownSegment]; rfl
      · simp [grownSegments,selected])
  exact equal.symm.trans success

#print axioms grown_pool_mapped
#print axioms grown_section_unique
#print axioms grown_mapped_preserved
end ElfDenotation.Growth
