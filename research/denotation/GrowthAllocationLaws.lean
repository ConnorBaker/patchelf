import GrowthElf
import GrowthReadLaws
import GrowthUnchangedLaws

namespace ElfDenotation.Growth

def ReturnsAt (file : Buffer) (reader : GrowRead α) (post : α → Prop) : Prop :=
  ∀ value, (reader.run file).value = .ok value → post value

theorem returnsAt_bind (file : Buffer) (reader : GrowRead α) (next : α → GrowRead β)
    (post : β → Prop)
    (continuation : ∀ item, (reader.run file).value = .ok item →
      ReturnsAt file (next item) post) : ReturnsAt file (reader >>= next) post := by
  intro value success
  obtain ⟨item,first,last⟩ := GrowRead.value_bind_success reader next file value success
  exact continuation item first value last

theorem returnsAt_pure (file : Buffer) (value : α) (post : α → Prop)
    (holds : post value) : ReturnsAt file (pure value) post := by
  intro actual success
  have same : value = actual := Except.ok.inj success
  simpa [same] using holds

/-- Success of the SAME vector-building computation exposes each computed
element. This is a general data-flow law, not another table reader. -/
theorem vector_ofFnM_success (reader : Fin n → GrowRead α) (file : Buffer)
    (values : Vector α n)
    (success : ((Vector.ofFnM reader).run file).value = .ok values) :
    ∀ i, ((reader i).run file).value = .ok values[i] := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [Vector.ofFnM_succ'] at success
    obtain ⟨head,headRead,rest⟩ := GrowRead.value_bind_success _ _ file values success
    obtain ⟨tail,tailRead,result⟩ := GrowRead.value_bind_success _ _ file values rest
    simp only [GrowRead.value_pure_instance] at result
    have same := Except.ok.inj result
    rw [← same]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using headRead
    · have item := ih (fun i => reader i.succ) tail tailRead j
      simpa using item

theorem vector_ofFnM_value (reader : Fin n → GrowRead α) (file : Buffer) :
    ((Vector.ofFnM reader).run file).value =
      (Vector.ofFnM (fun i => (reader i).run file |>.value) : Except String (Vector α n)) := by
  induction n with
  | zero => rw [Vector.ofFnM_zero,Vector.ofFnM_zero]; rfl
  | succ n ih =>
    rw [Vector.ofFnM_succ', Vector.ofFnM_succ', GrowRead.value_bind]
    cases head : ((reader 0).run file).value with
    | error error => simp [Bind.bind, Except.bind]
    | ok item =>
      simp only [Bind.bind, Except.bind]
      rw [GrowRead.value_bind_def, ih (fun i => reader i.succ)]
      cases tail : (Vector.ofFnM (fun i : Fin n => (reader i.succ).run file |>.value) :
          Except String (Vector α n)) <;>
        simp [Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem vector_ofFnM_of_pointwise (reader : Fin n → GrowRead α) (file : Buffer)
    (values : Vector α n)
    (pointwise : ∀ i, ((reader i).run file).value = .ok values[i]) :
    ((Vector.ofFnM reader).run file).value = .ok values := by
  rw [vector_ofFnM_value]
  have same : (fun i => (reader i).run file |>.value) =
      (fun i => (pure values[i] : Except String α)) := funext pointwise
  rw [same, Vector.ofFnM_pure]
  have eq : (Vector.ofFn fun i => values[i]) = values := by
    ext i hi
    simp
  rw [eq]
  rfl

/-- The returned vectors/addresses are the actual values computed by the
source observer. The proof follows the one do-computation; no second reader
or source-correspondence assumption is introduced. -/
theorem allocationDataAt_source_values (shape : Layout) (file : Buffer) :
    ReturnsAt file (allocationDataAt shape) (fun values =>
      ((Vector.ofFnM fun i : Fin shape.segments.size => shape.segments[i].meaning).run file).value =
          .ok values.segments ∧
      ((Vector.ofFnM fun i : Fin shape.sections.size => shape.sections[i].meaning).run file).value =
          .ok values.sections ∧
      ((r64 shape.strtab.offset).run file).value = .ok values.dynstrAddress ∧
      ((r64 shape.strsz.offset).run file).value = .ok values.dynstrSize) := by
  unfold allocationDataAt
  iterate 16
    apply returnsAt_bind
    intro item computed
  apply returnsAt_pure
  exact ⟨by assumption,by assumption,by assumption,by assumption⟩


theorem observe_data (file : Buffer) (source : Allocation)
    (success : (observe.run file).value = .ok source) :
    ((allocationDataAt source.layout).run file).value = .ok source.values := by
  obtain ⟨shape,_,observed⟩ :=
    GrowRead.value_bind_success layout allocationAt file source success
  obtain ⟨values,computed,same⟩ := GrowRead.value_map_success
    (fun values => (⟨shape,values⟩ : Allocation)) (allocationDataAt shape) file source observed
  cases source
  cases same
  exact computed

theorem observe_segment (file : Buffer) (source : Allocation)
    (success : (observe.run file).value = .ok source)
    (i : Fin source.layout.segments.size) :
    ((source.layout.segments[i].meaning).run file).value = .ok source.values.segments[i] := by
  have computed := allocationDataAt_source_values source.layout file source.values
    (observe_data file source success)
  exact vector_ofFnM_success _ file source.values.segments computed.1 i

theorem observe_section (file : Buffer) (source : Allocation)
    (success : (observe.run file).value = .ok source)
    (i : Fin source.layout.sections.size) :
    ((source.layout.sections[i].meaning).run file).value = .ok source.values.sections[i] := by
  have computed := allocationDataAt_source_values source.layout file source.values
    (observe_data file source success)
  exact vector_ofFnM_success _ file source.values.sections computed.2.1 i

theorem selectedSegment_execute (file : Buffer) (p : Plan file) :
    ((p.placement.loadRef.meaning).run (execute file p)).value = .ok
      (⟨p.placement.loadRef.kind,p.placement.loadRef.flags,
        p.placement.loadRef.fileOffset,p.placement.loadRef.virtualAddress,
        p.placement.loadSize file p.source p.request,
        p.placement.loadSize file p.source p.request⟩ : Segment) := by
  have fs := metadata_execute file p
    ⟨p.placement.loadRef.fileSize,p.placement.loadSize file p.source p.request⟩
    (by simp [metadata])
  have ms := metadata_execute file p
    ⟨p.placement.loadRef.memorySize,p.placement.loadSize file p.source p.request⟩
    (by simp [metadata])
  simp only [SegmentRef.meaning, GrowRead.value_bind_def, fs, ms,
    GrowRead.value_pure_instance, Bind.bind, Except.bind]

theorem selectedSection_execute (file : Buffer) (p : Plan file) :
    ((p.placement.sectionRef.meaning).run (execute file p)).value = .ok
      (⟨p.placement.sectionRef.kind,p.placement.address file,
        p.placement.fileOffset file,poolSize p.source p.request⟩ : Section) := by
  have addr := metadata_execute file p
    ⟨p.placement.sectionRef.address,p.placement.address file⟩ (by simp [metadata])
  have off := metadata_execute file p
    ⟨p.placement.sectionRef.fileOffset,p.placement.fileOffset file⟩ (by simp [metadata])
  have size := metadata_execute file p
    ⟨p.placement.sectionRef.size,poolSize p.source p.request⟩ (by simp [metadata])
  simp only [SectionRef.meaning, GrowRead.value_bind_def, addr, off, size,
    GrowRead.value_pure_instance, Bind.bind, Except.bind]


theorem SegmentRef.meaning_shape (ref : SegmentRef) (file : Buffer) :
    ReturnsAt file ref.meaning (fun segment =>
      segment.kind = ref.kind ∧ segment.flags = ref.flags ∧
      segment.fileOffset = ref.fileOffset ∧ segment.virtualAddress = ref.virtualAddress) := by
  unfold SegmentRef.meaning
  iterate 2
    apply returnsAt_bind
    intro item computed
  apply returnsAt_pure
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem SectionRef.meaning_shape (ref : SectionRef) (file : Buffer) :
    ReturnsAt file ref.meaning (fun sec => sec.kind = ref.kind) := by
  unfold SectionRef.meaning
  iterate 3
    apply returnsAt_bind
    intro item computed
  apply returnsAt_pure
  rfl

theorem observe_segment_shape (file : Buffer) (source : Allocation)
    (success : (observe.run file).value = .ok source)
    (i : Fin source.layout.segments.size) :
    source.values.segments[i].kind = source.layout.segments[i].kind ∧
    source.values.segments[i].flags = source.layout.segments[i].flags ∧
    source.values.segments[i].fileOffset = source.layout.segments[i].fileOffset ∧
    source.values.segments[i].virtualAddress = source.layout.segments[i].virtualAddress :=
  SegmentRef.meaning_shape _ file _ (observe_segment file source success i)

theorem observe_section_shape (file : Buffer) (source : Allocation)
    (success : (observe.run file).value = .ok source)
    (i : Fin source.layout.sections.size) :
    source.values.sections[i].kind = source.layout.sections[i].kind :=
  SectionRef.meaning_shape _ file _ (observe_section file source success i)


theorem allocationDataAt_source_runpath (shape : Layout) (file : Buffer) :
    ReturnsAt file (allocationDataAt shape) (fun values =>
      ∃ index, ((r64 shape.runpath.offset).run file).value = .ok index ∧
        ((cstringAt values.dynstrOffset values.dynstrSize index).run file).value =
          .ok values.runpath) := by
  unfold allocationDataAt
  iterate 12
    apply returnsAt_bind
    intro item computed
  apply returnsAt_bind
  intro index indexRead
  apply returnsAt_bind
  intro path pathRead
  iterate 2
    apply returnsAt_bind
    intro item computed
  apply returnsAt_pure
  exact ⟨index,indexRead,pathRead⟩

theorem observe_runpath (file : Buffer) (source : Allocation)
    (success : (observe.run file).value = .ok source) :
    ∃ index, ((r64 source.layout.runpath.offset).run file).value = .ok index ∧
      ((cstringAt source.dynstrOffset source.dynstrSize index).run file).value =
        .ok source.runpath :=
  allocationDataAt_source_runpath source.layout file source.values (observe_data file source success)


theorem GrowRead.value_lift (value : Except String α) (file : Buffer) :
    ((GrowRead.lift value).run file).value = value := by
  cases value <;> rfl

theorem GrowRead.require_success (condition : Bool) (message : String) (file : Buffer)
    (result : Unit) (success : ((GrowRead.require condition message).run file).value = .ok result) :
    condition = true := by
  cases condition <;> simp_all

theorem allocationDataAt_source_invariants (shape : Layout) (file : Buffer) :
    ReturnsAt file (allocationDataAt shape) (fun values =>
      mapped values.segments.toArray shape.dynamic.virtualAddress shape.dynamicSize =
        .ok shape.dynamic.fileOffset ∧
      values.dynstrSize > 0 ∧
      (shape.dynamicEntries.all fun e => e.tag != 0x7ffffffd && e.tag != 0x7fffffff) = true) := by
  unfold allocationDataAt
  apply returnsAt_bind
  intro segments segmentRead
  iterate 2
    apply returnsAt_bind
    intro item computed
  apply returnsAt_bind
  intro dynamicBase dynamicRead
  apply returnsAt_bind
  intro dynamicUnit dynamicCheck
  iterate 4
    apply returnsAt_bind
    intro item computed
  apply returnsAt_bind
  intro sizeUnit sizeCheck
  iterate 4
    apply returnsAt_bind
    intro item computed
  apply returnsAt_bind
  intro auxUnit auxCheck
  apply returnsAt_bind
  intro aliases aliasesRead
  apply returnsAt_pure
  have dynamicEq := GrowRead.require_success _ _ file dynamicUnit dynamicCheck
  have positive := GrowRead.require_success _ _ file sizeUnit sizeCheck
  have aux := GrowRead.require_success _ _ file auxUnit auxCheck
  simp only [beq_iff_eq] at dynamicEq
  rw [GrowRead.value_lift] at dynamicRead
  exact ⟨by simpa [dynamicEq] using dynamicRead, by simpa using positive,aux⟩

theorem observe_invariants (file : Buffer) (source : Allocation)
    (success : (observe.run file).value = .ok source) :
    mapped source.segments source.layout.dynamic.virtualAddress source.layout.dynamicSize =
      .ok source.layout.dynamic.fileOffset ∧
    source.dynstrSize > 0 ∧
    (source.layout.dynamicEntries.all fun e => e.tag != 0x7ffffffd && e.tag != 0x7fffffff) = true :=
  allocationDataAt_source_invariants source.layout file source.values (observe_data file source success)



theorem allocationDataAt_source_validators (shape : Layout) (file : Buffer) :
    ReturnsAt file (allocationDataAt shape) (fun values =>
      ((validateSegments values.segments).run file).value = .ok () ∧
      ((validateSections values.sections).run file).value = .ok ()) := by
  unfold allocationDataAt
  iterate 2
    apply returnsAt_bind
    intro item computed
  apply returnsAt_bind
  intro segmentUnit segmentsValid
  iterate 3
    apply returnsAt_bind
    intro item computed
  apply returnsAt_bind
  intro sectionUnit sectionsValid
  iterate 9
    apply returnsAt_bind
    intro item computed
  apply returnsAt_pure
  cases segmentUnit
  cases sectionUnit
  exact ⟨segmentsValid,sectionsValid⟩

theorem observe_validators (file : Buffer) (source : Allocation)
    (success : (observe.run file).value = .ok source) :
    ((validateSegments source.values.segments).run file).value = .ok () ∧
    ((validateSections source.values.sections).run file).value = .ok () :=
  allocationDataAt_source_validators source.layout file source.values (observe_data file source success)


theorem layout_uniqueValues (file : Buffer) :
    ReturnsAt file layout (fun shape =>
      uniqueValue shape.dynamicEntries 5 = .ok shape.strtab ∧
      uniqueValue shape.dynamicEntries 10 = .ok shape.strsz ∧
      uniqueValue shape.dynamicEntries 29 = .ok shape.runpath) := by
  unfold layout
  iterate 18
    apply returnsAt_bind
    intro item computed
  dsimp only
  split
  · iterate 7
      apply returnsAt_bind
      intro item computed
    apply returnsAt_pure
    constructor
    · rwa [← GrowRead.value_lift (uniqueValue _ 5) file]
    constructor
    · rwa [← GrowRead.value_lift (uniqueValue _ 10) file]
    · rwa [← GrowRead.value_lift (uniqueValue _ 29) file]
  · apply returnsAt_bind
    intro dynamic impossible
    simp only [GrowRead.value_fail] at impossible
    cases impossible



theorem allocationDataAt_source_aliases (shape : Layout) (file : Buffer) :
    ReturnsAt file (allocationDataAt shape) (fun values =>
      ((aliasesAt shape.dynamicEntries values.dynstrOffset values.dynstrSize).run file).value =
        .ok values.aliases) := by
  unfold allocationDataAt
  iterate 16
    apply returnsAt_bind
    intro item computed
  apply returnsAt_pure
  assumption

theorem observe_aliases (file : Buffer) (source : Allocation)
    (success : (observe.run file).value = .ok source) :
    ((aliasesAt source.layout.dynamicEntries source.dynstrOffset source.dynstrSize).run file).value =
      .ok source.aliases :=
  allocationDataAt_source_aliases source.layout file source.values (observe_data file source success)

def grownSegment (file : Buffer) (p : Plan file) : Segment :=
  {p.placement.load with
    fileSize := p.placement.loadSize file p.source p.request
    memorySize := p.placement.loadSize file p.source p.request}

def grownSection (file : Buffer) (p : Plan file) : Section :=
  {p.source.values.sections[p.source.values.dynstrSection] with
    address := p.placement.address file
    fileOffset := p.placement.fileOffset file
    size := poolSize p.source p.request}


def grownSegments (file : Buffer) (p : Plan file) : Vector Segment p.source.layout.segments.size :=
  Vector.ofFn fun i => if i = p.source.lastLoadIndex then grownSegment file p
    else p.source.values.segments[i]

def grownSections (file : Buffer) (p : Plan file) : Vector Section p.source.layout.sections.size :=
  Vector.ofFn fun i => if i = p.source.values.dynstrSection then grownSection file p
    else p.source.values.sections[i]

theorem selectedSegment_execute_update (file : Buffer) (p : Plan file) :
    ((p.placement.loadRef.meaning).run (execute file p)).value = .ok (grownSegment file p) := by
  have stable := observe_segment_shape file p.source p.observed p.source.lastLoadIndex
  change p.placement.load.kind = p.placement.loadRef.kind ∧
    p.placement.load.flags = p.placement.loadRef.flags ∧
    p.placement.load.fileOffset = p.placement.loadRef.fileOffset ∧
    p.placement.load.virtualAddress = p.placement.loadRef.virtualAddress at stable
  have same : grownSegment file p =
      (⟨p.placement.loadRef.kind,p.placement.loadRef.flags,
        p.placement.loadRef.fileOffset,p.placement.loadRef.virtualAddress,
        p.placement.loadSize file p.source p.request,
        p.placement.loadSize file p.source p.request⟩ : Segment) := by
    simp only [grownSegment,stable.1,stable.2.1,stable.2.2.1,stable.2.2.2]
  rw [same]
  exact selectedSegment_execute file p

theorem selectedSection_execute_update (file : Buffer) (p : Plan file) :
    ((p.placement.sectionRef.meaning).run (execute file p)).value = .ok (grownSection file p) := by
  have stable := observe_section_shape file p.source p.observed p.source.values.dynstrSection
  change p.source.values.sections[p.source.values.dynstrSection].kind =
    p.placement.sectionRef.kind at stable
  have same : grownSection file p =
      (⟨p.placement.sectionRef.kind,p.placement.address file,
        p.placement.fileOffset file,poolSize p.source p.request⟩ : Section) := by
    simp only [grownSection,stable]
  rw [same]
  exact selectedSection_execute file p

theorem grownSegments_execute (file : Buffer) (p : Plan file) :
    ((Vector.ofFnM fun i : Fin p.source.layout.segments.size =>
      p.source.layout.segments[i].meaning).run (execute file p)).value =
        .ok (grownSegments file p) := by
  apply vector_ofFnM_of_pointwise
  intro i
  by_cases same : i = p.source.lastLoadIndex
  · subst i
    simpa [grownSegments,Plan.placement,choosePlacement] using
      selectedSegment_execute_update file p
  · have different : i.val ≠ p.placement.loadIndex := by
      simpa only [Plan.placement,choosePlacement] using (Fin.val_ne_iff.mpr same)
    rw [unchangedSegment_execute file p i different]
    simpa [grownSegments,same] using
      observe_segment file p.source p.observed i

theorem grownSections_execute (file : Buffer) (p : Plan file) :
    ((Vector.ofFnM fun i : Fin p.source.layout.sections.size =>
      p.source.layout.sections[i].meaning).run (execute file p)).value =
        .ok (grownSections file p) := by
  apply vector_ofFnM_of_pointwise
  intro i
  by_cases same : i = p.source.values.dynstrSection
  · subst i
    simpa [grownSections,Plan.placement,choosePlacement] using
      selectedSection_execute_update file p
  · have different : i.val ≠ p.source.dynstrSection := Fin.val_ne_iff.mpr same
    rw [unchangedSection_execute file p i different]
    simpa [grownSections,same] using
      observe_section file p.source p.observed i


theorem certified_success (result : Except String α) (value : α)
    (success : result = .ok value) : certified result = .ok ⟨value,success⟩ := by
  cases success
  rfl

/-- Compositional success of the actual allocation observer. The hypotheses
are evaluations of its own components; placement geometry discharges these
before the public growth theorem, rather than assuming a valid output. -/
theorem allocationDataAt_isOk (shape : Layout) (file : Buffer)
    (segments : Vector Segment shape.segments.size)
    (sections : Vector Section shape.sections.size)
    (address size base index : Nat) (path : List UInt8)
    (segmentsRead : ((Vector.ofFnM fun i : Fin shape.segments.size =>
      shape.segments[i].meaning).run file).value = .ok segments)
    (hasLoad : loadIndices segments ≠ [])
    (segmentsValid : ((validateSegments segments).run file).value = .ok ())
    (dynamicMapping : mapped segments.toArray shape.dynamic.virtualAddress shape.dynamicSize =
      .ok shape.dynamic.fileOffset)
    (sectionsRead : ((Vector.ofFnM fun i : Fin shape.sections.size =>
      shape.sections[i].meaning).run file).value = .ok sections)
    (sectionsValid : ((validateSections sections).run file).value = .ok ())
    (addressRead : ((r64 shape.strtab.offset).run file).value = .ok address)
    (sizeRead : ((r64 shape.strsz.offset).run file).value = .ok size)
    (positive : size > 0)
    (poolMapping : mapped segments.toArray address size = .ok base)
    (selected : (selectUnique (List.finRange shape.sections.size) fun i =>
      let sec := sections[i]
      sec.kind == 3 && sec.address == address && sec.fileOffset == base && sec.size ≥ size).isOk = true)
    (indexRead : ((r64 shape.runpath.offset).run file).value = .ok index)
    (pathRead : ((cstringAt base size index).run file).value = .ok path)
    (supportedTags : (shape.dynamicEntries.all fun e =>
      e.tag != 0x7ffffffd && e.tag != 0x7fffffff) = true)
    (aliasesRead : ((aliasesAt shape.dynamicEntries base size).run file).value.isOk = true) :
    ((allocationDataAt shape).run file).value.isOk = true := by
  cases selectedResult : selectUnique (List.finRange shape.sections.size) (fun i =>
      let sec := sections[i]
      sec.kind == 3 && sec.address == address && sec.fileOffset == base && sec.size ≥ size) with
  | error error =>
    rw [selectedResult] at selected
    cases selected
  | ok sectionIndex =>
    cases aliasResult : ((aliasesAt shape.dynamicEntries base size).run file).value with
    | error error =>
      rw [aliasResult] at aliasesRead
      cases aliasesRead
    | ok aliases =>
      simp only [allocationDataAt,GrowRead.value_bind_def,GrowRead.value_lift,
        GrowRead.value_require,GrowRead.value_pure_instance,
        segmentsRead,sectionsRead,segmentsValid,sectionsValid,dynamicMapping,
        addressRead,sizeRead,selectedResult,indexRead,pathRead,
        supportedTags,aliasResult,ensureProp,dite_eq_left hasLoad,certified_success _ base poolMapping,
        positive,decide_true,beq_self_eq_true,ite_true,Bind.bind,Except.bind,
        Except.isOk]
      rfl

#print axioms observe_segment
#print axioms selectedSegment_execute
#print axioms selectedSection_execute
end ElfDenotation.Growth
