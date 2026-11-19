import PlacedSectionKinds
import TableObservation

namespace ElfDenotation.IsolatedLoad
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDocument UsefulConstruction

/-- Exact source-generated write support avoids this declared scalar field. -/
def UntouchedSectionField (image : Image) (w : Program) (sink index : Nat) (field : FieldSpec) : Prop :=
  ∀ x ∈ offsetFields image w sink,
    x.1+8 ≤ image.header.shoff.val+64*index+field.offset ∨
      image.header.shoff.val+64*index+field.offset+field.width ≤ x.1

private theorem section_at {header : HeaderValues .elf64} (read : SectionVersions.readSections target order header = .ok rows)
    (inside : i < rows.length) :
    ((Schema.readRow order (sectionTable .elf64) (header.shoff.val+i*64)).run target).value = .ok rows[i] := by
  unfold SectionVersions.readSections at read
  simp only [Bind.bind,Except.bind] at read
  split at read
  · cases read
  · have relation := List.mapM_eq_ok_iff_forall₂.mp read
    have count : header.shnum.val = rows.length := by simpa using relation.length_eq
    simpa using relation.get (i := i) (by simpa [count] using inside) inside

/-- Generic actual row-field retention. Target grounding comes from the actual
readSections call, never from a supplied decoded-row interpretation. -/
theorem placed_section_field (before : DirectBoundary.Boundary src) (w : Program)
    (p : Placement src edited budget)
    (made : makePlacement src edited old width sink budget (offsetFields before.image w sink) = .ok p)
    (sourceAt : before.image.sections.rows[index]? = some sourceRow)
    (targetRead : SectionVersions.readSections (emit before.image.order p) before.image.order
      before.image.header = .ok rows)
    (count : rows.length = before.image.sections.rows.length)
    (slot : Slot) (field : FieldSpec) (present : locate (sectionTable .elf64) slot = some field)
    (untouched : UntouchedSectionField before.image w sink index field) :
    ∃ targetRow, rows[index]? = some targetRow ∧
      SectionVersions.field targetRow slot = SectionVersions.field sourceRow slot := by
  let base := before.image.header.shoff.val+64*index
  let target := emit before.image.order p
  have inside := (List.getElem?_eq_some_iff.mp sourceAt).1
  have sourceEq := (List.getElem?_eq_some_iff.mp sourceAt).2
  have sourceRead := source_section_row before index inside
  rw [sourceEq] at sourceRead
  change ((Schema.readRow before.image.order (sectionTable .elf64)
    (before.image.header.shoff.val+index*64)).run src).value = _ at sourceRead
  rw [Nat.mul_comm index 64] at sourceRead
  have sourceFit := (source_row_wire src _ _ _ _ sourceRead).1
  change (⟨base⟩ : Span (rowSize (sectionTable .elf64))).Fits src at sourceFit
  have grows : src.size ≤ target.size := by
    change src.size ≤ p.sink+p.width
    have := p.placed
    omega
  have targetFit : (⟨base⟩ : Span (rowSize (sectionTable .elf64))).Fits target := Nat.le_trans sourceFit grows
  have fieldBound := locate_bounds (sectionTable .elf64) slot field present
  have sourceScalarFit : (⟨base+field.offset⟩ : Span field.width).Fits src := by
    have : base+rowSize (sectionTable .elf64) ≤ src.size := sourceFit
    change base+field.offset+field.width ≤ src.size
    omega
  have targetScalarFit : (⟨base+field.offset⟩ : Span field.width).Fits target := Nat.le_trans sourceScalarFit grows
  have scalarSame : ((readNatural before.image.order field.width (base+field.offset)).run target).value =
      ((readNatural before.image.order field.width (base+field.offset)).run src).value := by
    rw [readNatural_field _ _ _ target targetScalarFit,readNatural_field _ _ _ src sourceScalarFit]
    apply congrArg (fun bytes : Fin field.width → UInt8 => Except.ok ((scalar before.image.order field.width) bytes).val)
    funext j
    have bound : base+field.offset+j.val < src.size := by
      have := j.isLt
      have fit : base+field.offset+field.width ≤ src.size := sourceScalarFit
      omega
    have larger := Nat.lt_of_lt_of_le bound grows
    have retained := retained_byte (order := before.image.order) p bound (by
      intro u hu
      obtain ⟨x,hx,atByte⟩ := written_field p made hu
      have frame := untouched x hx
      rw [atByte]
      dsimp [base] at *
      have := j.isLt
      omega)
    change target.byte (base+field.offset+j.val) = _ at retained
    simpa only [Span.field,Field.getBytes,Field.index,Buffer.byte,bound,larger,↓reduceDIte] using retained
  have targetInside : index < rows.length := by omega
  have targetRow := section_at targetRead targetInside
  rw [Nat.mul_comm index 64] at targetRow
  have sourceProjection := Schema.readRow_projection src before.image.order (sectionTable .elf64)
    base slot field present sourceFit
  have targetProjection := Schema.readRow_projection target before.image.order (sectionTable .elf64)
    base slot field present targetFit
  rw [sourceRead] at sourceProjection
  rw [targetRow] at targetProjection
  refine ⟨rows[index],List.getElem?_eq_getElem targetInside,?_⟩
  exact Except.ok.inj (targetProjection.trans (scalarSame.trans sourceProjection.symm))

/-- Generated section writes change only offset/size, so link and entry stride
are retained for every source row, independent of its allocation flags. -/
theorem stable_section_field (image : Image) (w : Program) (tables : SeparateTables image)
    (inside : index < image.sections.rows.length)
    (field : FieldSpec) (stable : field.offset+field.width ≤ 24 ∨ 40 ≤ field.offset)
    (within : field.offset+field.width ≤ 64) :
    UntouchedSectionField image w sink index field := by
  intro x member
  rcases field_location image member with ⟨j,r,pos,loc,_⟩ | ⟨j,hj,loc⟩
  · have := (List.getElem?_eq_some_iff.mp pos).1
    unfold SeparateTables at tables
    omega
  · dsimp at loc
    by_cases j = index <;> omega

/-- Stationarity is the exact source-generated footprint condition, not an
address ordering restriction. Later linked pools are admitted when untouched. -/
def StationarySectionWindow (image : Image) (w : Program) (sink index : Nat) : Prop :=
  ∀ x ∈ offsetFields image w sink,
    x.1+8 ≤ image.header.shoff.val+64*index+24 ∨
      image.header.shoff.val+64*index+40 ≤ x.1

/-- The real emitted section table retains the selected row's numeric link and
stride, and the stationary linked row's complete offset and size. -/
theorem placed_selected_linked_fields (before : DirectBoundary.Boundary src) (w : Program)
    (p : Placement src edited budget)
    (made : makePlacement src edited old width sink budget (offsetFields before.image w sink) = .ok p)
    (tables : SeparateTables before.image)
    (sourceLinked : before.image.sections.rows[SectionVersions.field before.image.layout.sectionRow .link]? = some linked)
    (stationary : StationarySectionWindow before.image w sink
      (SectionVersions.field before.image.layout.sectionRow .link)) :
    ∃ rows selected targetLinked,
      SectionVersions.readSections (emit before.image.order p) before.image.order before.image.header = .ok rows ∧
      rows[before.image.layout.binding.index]? = some selected ∧
      rows[SectionVersions.field before.image.layout.sectionRow .link]? = some targetLinked ∧
      SectionVersions.field selected .link = SectionVersions.field before.image.layout.sectionRow .link ∧
      SectionVersions.field selected .entrySize = SectionVersions.field before.image.layout.sectionRow .entrySize ∧
      SectionVersions.field targetLinked .kind = SectionVersions.field linked .kind ∧
      SectionVersions.field targetLinked .address = SectionVersions.field linked .address ∧
      SectionVersions.field targetLinked .offset = SectionVersions.field linked .offset ∧
      SectionVersions.field targetLinked .fileSize = SectionVersions.field linked .fileSize := by
  obtain ⟨rows,read,kinds⟩ := placed_section_kinds before w p made tables
  have count := congrArg List.length kinds
  simp only [List.length_map] at count
  have inside := (List.getElem?_eq_some_iff.mp before.image.layout.sectionSelected).1
  obtain ⟨selected,selectedAt,link⟩ := placed_section_field before w p made before.image.layout.sectionSelected read count
    .link ⟨40,4⟩ (by decide) (stable_section_field before.image w tables inside _ (by decide) (by decide))
  obtain ⟨selected',selectedAt',stride⟩ := placed_section_field before w p made before.image.layout.sectionSelected read count
    .entrySize ⟨56,8⟩ (by decide) (stable_section_field before.image w tables inside _ (by decide) (by decide))
  rw [selectedAt] at selectedAt'
  cases selectedAt'
  have offsetUntouched : UntouchedSectionField before.image w sink
      (SectionVersions.field before.image.layout.sectionRow .link) ⟨24,8⟩ := by
    intro x hx
    have := stationary x hx
    dsimp only
    omega
  have sizeUntouched : UntouchedSectionField before.image w sink
      (SectionVersions.field before.image.layout.sectionRow .link) ⟨32,8⟩ := by
    intro x hx
    have := stationary x hx
    dsimp only
    omega
  obtain ⟨targetLinked,targetAt,offset⟩ := placed_section_field before w p made sourceLinked read count
    .offset ⟨24,8⟩ (by decide) offsetUntouched
  obtain ⟨targetLinked',targetAt',size⟩ := placed_section_field before w p made sourceLinked read count
    .fileSize ⟨32,8⟩ (by decide) sizeUntouched
  rw [targetAt] at targetAt'
  cases targetAt'
  have linkedInside := (List.getElem?_eq_some_iff.mp sourceLinked).1
  obtain ⟨linkedKind,kindAt,kind⟩ := placed_section_field before w p made sourceLinked read count
    .kind ⟨4,4⟩ (by decide) (stable_section_field before.image w tables linkedInside _ (by decide) (by decide))
  rw [targetAt] at kindAt
  cases kindAt
  obtain ⟨linkedAddress,addressAt,address⟩ := placed_section_field before w p made sourceLinked read count
    .address ⟨16,8⟩ (by decide) (stable_section_field before.image w tables linkedInside _ (by decide) (by decide))
  rw [targetAt] at addressAt
  cases addressAt
  exact ⟨rows,selected,targetLinked,read,selectedAt,targetAt,link,stride,kind,address,offset,size⟩

end ElfDenotation.IsolatedLoad
