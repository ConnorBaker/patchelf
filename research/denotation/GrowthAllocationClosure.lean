import GrowthAllocationGeometry
import ValidatorWP
import GrowthAliasesLaws

namespace ElfDenotation.Growth
open WPComparison

theorem grownSegments_hasLoad (file : Buffer) (p : Plan file) :
    loadIndices (grownSegments file p) ≠ [] := by
  have selected : (grownSegments file p)[p.source.lastLoadIndex].kind = 1 := by
    simpa [grownSegments,grownSegment,Plan.placement] using p.admitted.loadKind
  have member : p.source.lastLoadIndex ∈ loadIndices (grownSegments file p) := by
    apply List.mem_filter.mpr
    exact ⟨by simp,beq_iff_eq.mpr selected⟩
  intro empty
  rw [empty] at member
  cases member

theorem execute_grows_strict (file : Buffer) (p : Plan file) :
    file.size < (execute file p).size := by
  simp only [execute_size,Plan.suffix,List.length_append,List.length_replicate,
    List.length_map,List.length_range,List.length_singleton]
  omega

theorem grown_pool_file_end (file : Buffer) (p : Plan file) :
    p.placement.fileOffset file+poolSize p.source p.request = (execute file p).size := by
  simp only [Placement.fileOffset,poolSize,execute_size,Plan.suffix,List.length_append,
    List.length_replicate,List.length_map,List.length_range,List.length_singleton]
  omega

theorem grownSegments_bounds (file : Buffer) (p : Plan file)
    (i : Fin p.source.layout.segments.size) : SegmentGood (execute file p) (grownSegments file p)[i] := by
  have source := validateSegments_bounds file p.source.values.segments
    (observe_validators file p.source p.observed).1 i
  by_cases same : i = p.source.lastLoadIndex
  · subst i
    have row : (grownSegments file p)[p.source.lastLoadIndex] = grownSegment file p := by
      simp [grownSegments]
    rw [row]
    refine ⟨Nat.le_refl _,p.admitted.virtualBound,?_⟩
    have offset := placement_load_offset_le file p
    have endFile := grown_pool_file_end file p
    change p.placement.load.fileOffset+
      (p.placement.fileOffset file+poolSize p.source p.request-p.placement.load.fileOffset) ≤ _
    omega
  · simpa [grownSegments,same,SegmentGood] using
      (show p.source.values.segments[i].fileSize ≤ p.source.values.segments[i].memorySize ∧
        p.source.values.segments[i].virtualAddress+p.source.values.segments[i].memorySize ≤ 2^64 ∧
        p.source.values.segments[i].fileOffset+p.source.values.segments[i].fileSize ≤ (execute file p).size
        from ⟨source.1,source.2.1,Nat.le_trans source.2.2 (execute_grows file p)⟩)


theorem grownSections_bounds (file : Buffer) (p : Plan file)
    (i : Fin p.source.layout.sections.size) : SectionGood (execute file p) (grownSections file p)[i] := by
  have source := validateSections_bounds file p.source.values.sections
    (observe_validators file p.source p.observed).2 i
  by_cases same : i = p.source.values.dynstrSection
  · subst i
    have row : (grownSections file p)[p.source.values.dynstrSection] = grownSection file p := by
      simp [grownSections]
    rw [row]
    intro _
    exact Nat.le_of_eq (grown_pool_file_end file p)
  · intro ordinary
    have row : (grownSections file p)[i] = p.source.values.sections[i] := by
      simp [grownSections,same]
    rw [row] at ordinary ⊢
    exact Nat.le_trans (source ordinary) (execute_grows file p)

theorem grownSegments_valid (file : Buffer) (p : Plan file) :
    ((validateSegments (grownSegments file p)).run (execute file p)).value = .ok () := by
  apply (validateSegments_iff _ _).mpr
  intro segment member
  obtain ⟨i,inside,same⟩ := List.mem_iff_getElem.mp member
  have actual := grownSegments_bounds file p ⟨i,by simpa using inside⟩
  simpa [← same] using actual

theorem grownSections_valid (file : Buffer) (p : Plan file) :
    ((validateSections (grownSections file p)).run (execute file p)).value = .ok () := by
  apply (validateSections_iff _ _).mpr
  intro sec member
  obtain ⟨i,inside,same⟩ := List.mem_iff_getElem.mp member
  have actual := grownSections_bounds file p ⟨i,by simpa using inside⟩
  simpa [← same] using actual


theorem sourceSizeBounds (file : Buffer) (p : Plan file)
    (i : Fin p.source.layout.segments.size) :
    p.source.values.segments[i].fileSize ≤ p.source.values.segments[i].memorySize :=
  (validateSegments_bounds file p.source.values.segments
    (observe_validators file p.source p.observed).1 i).1

theorem sourceSectionBounds (file : Buffer) (p : Plan file)
    (i : Fin p.source.layout.sections.size) :
    p.source.values.sections[i].kind ≠ 8 →
      p.source.values.sections[i].fileOffset+p.source.values.sections[i].size ≤ file.size :=
  validateSections_bounds file p.source.values.sections
    (observe_validators file p.source p.observed).2 i

theorem grownSectionSelection_isOk (file : Buffer) (p : Plan file) :
    (selectUnique (List.finRange p.source.layout.sections.size) fun i =>
      let sec := (grownSections file p)[i]
      sec.kind == 3 && sec.address == p.placement.address file &&
      sec.fileOffset == p.placement.fileOffset file &&
      sec.size ≥ poolSize p.source p.request).isOk = true := by
  have unique := grown_section_unique file p (sourceSectionBounds file p)
  change (List.finRange p.source.layout.sections.size).filter (fun i =>
      let sec := (grownSections file p)[i]
      sec.kind == 3 && sec.address == p.placement.address file &&
      sec.fileOffset == p.placement.fileOffset file &&
      sec.size ≥ poolSize p.source p.request) = [p.source.values.dynstrSection] at unique
  unfold selectUnique
  split
  · rfl
  · simp_all

theorem allocationDataAt_execute_isOk (file : Buffer) (p : Plan file) :
    ((allocationDataAt p.source.layout).run (execute file p)).value.isOk = true := by
  apply allocationDataAt_isOk p.source.layout (execute file p)
    (grownSegments file p) (grownSections file p) (p.placement.address file)
    (poolSize p.source p.request) (p.placement.fileOffset file) p.source.dynstrSize p.request.data
  · exact grownSegments_execute file p
  · exact grownSegments_hasLoad file p
  · exact grownSegments_valid file p
  · exact grown_mapped_preserved file p _ _ _
      (observe_invariants file p.source p.observed).1 (sourceSizeBounds file p)
  · exact grownSections_execute file p
  · exact grownSections_valid file p
  · exact metadata_execute file p ⟨p.source.layout.strtab,p.placement.address file⟩ (by simp [metadata])
  · exact metadata_execute file p ⟨p.source.layout.strsz,poolSize p.source p.request⟩ (by simp [metadata])
  · exact pool_positive file p
  · exact grown_pool_mapped file p (sourceSizeBounds file p)
  · exact grownSectionSelection_isOk file p
  · exact metadata_execute file p ⟨p.source.layout.runpath,p.source.dynstrSize⟩ (by simp [metadata])
  · exact freshCString_execute file p
  · exact (observe_invariants file p.source p.observed).2.2
  · rw [aliases_execute file p]
    rfl


theorem allocationAt_execute_exists (file : Buffer) (p : Plan file) :
    ∃ values : AllocationData p.source.layout,
      ((allocationDataAt p.source.layout).run (execute file p)).value = .ok values ∧
      (observe.run (execute file p)).value = .ok ⟨p.source.layout,values⟩ := by
  have successful := allocationDataAt_execute_isOk file p
  cases computed : ((allocationDataAt p.source.layout).run (execute file p)).value with
  | error error => rw [computed] at successful; cases successful
  | ok values =>
    refine ⟨values,rfl,?_⟩
    have selected : (layout.run (execute file p)).value = .ok p.source.layout := by
      rw [layout_execute file p]
      exact observe_layout file p.source p.observed
    simp only [observe,GrowRead.value_bind_def,selected,Bind.bind,Except.bind,
      allocationAt,GrowRead.value_map,computed,Except.map]

theorem execute_observe_semantics (file : Buffer) (p : Plan file) :
    ∃ values : AllocationData p.source.layout,
      (observe.run (execute file p)).value = .ok ⟨p.source.layout,values⟩ ∧
      values.segments = grownSegments file p ∧
      values.sections = grownSections file p ∧
      values.dynstrAddress = p.placement.address file ∧
      values.dynstrOffset = p.placement.fileOffset file ∧
      values.dynstrSize = poolSize p.source p.request ∧
      values.runpath = p.request.data ∧
      values.aliases = replaceRunpath p.request.data p.source.aliases := by
  obtain ⟨values,dataRead,observed⟩ := allocationAt_execute_exists file p
  have projected := allocationDataAt_source_values p.source.layout (execute file p) values dataRead
  have segmentsEq : values.segments = grownSegments file p :=
    (Except.ok.inj ((grownSegments_execute file p).symm.trans projected.1)).symm
  have sectionsEq : values.sections = grownSections file p :=
    (Except.ok.inj ((grownSections_execute file p).symm.trans projected.2.1)).symm
  have addressEq : values.dynstrAddress = p.placement.address file :=
    (Except.ok.inj ((metadata_execute file p
      ⟨p.source.layout.strtab,p.placement.address file⟩ (by simp [metadata])).symm.trans projected.2.2.1)).symm
  have sizeEq : values.dynstrSize = poolSize p.source p.request :=
    (Except.ok.inj ((metadata_execute file p
      ⟨p.source.layout.strsz,poolSize p.source p.request⟩ (by simp [metadata])).symm.trans projected.2.2.2)).symm
  have mapping := values.dynstrMapping
  rw [segmentsEq,addressEq,sizeEq,grown_pool_mapped file p (sourceSizeBounds file p)] at mapping
  have baseEq : values.dynstrOffset = p.placement.fileOffset file := (Except.ok.inj mapping).symm
  obtain ⟨index,indexRead,pathRead⟩ := allocationDataAt_source_runpath p.source.layout (execute file p) values dataRead
  have indexEq : index = p.source.dynstrSize :=
    (Except.ok.inj ((metadata_execute file p
      ⟨p.source.layout.runpath,p.source.dynstrSize⟩ (by simp [metadata])).symm.trans indexRead)).symm
  rw [baseEq,sizeEq,indexEq] at pathRead
  have pathEq : values.runpath = p.request.data :=
    (Except.ok.inj ((freshCString_execute file p).symm.trans pathRead)).symm
  have aliasesRead := allocationDataAt_source_aliases p.source.layout (execute file p) values dataRead
  dsimp only at aliasesRead
  rw [baseEq,sizeEq,aliases_execute file p] at aliasesRead
  have aliasesEq := (Except.ok.inj aliasesRead).symm
  exact ⟨values,observed,segmentsEq,sectionsEq,addressEq,baseEq,sizeEq,pathEq,aliasesEq⟩


theorem plan_request (file : Buffer) (request : ByteString) (p : Plan file)
    (success : plan file request = .ok p) : p.request = request := by
  unfold plan at success
  split at success
  · cases success
  · split at success
    · have same := Except.ok.inj success
      rw [← same]
    · cases success

theorem supported_execute_observation (file : Buffer) (request : ByteString)
    (supported : Supported file request) :
    ∃ p : Plan file, plan file request = .ok p ∧
      ∃ values : AllocationData p.source.layout,
        (observe.run (execute file p)).value = .ok ⟨p.source.layout,values⟩ ∧
        values.runpath = request.data ∧
        values.aliases = replaceRunpath request.data p.source.aliases := by
  obtain ⟨p,planned⟩ := supported_plan_success file request supported
  obtain ⟨values,observed,_,_,_,_,_,path,aliases⟩ := execute_observe_semantics file p
  have same := plan_request file request p planned
  exact ⟨p,planned,values,observed,by simpa [same] using path,by simpa [same] using aliases⟩

#print axioms supported_execute_observation
#print axioms allocationDataAt_execute_isOk
#print axioms execute_observe_semantics
end ElfDenotation.Growth
