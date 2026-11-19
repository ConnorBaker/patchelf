import PlacedSectionKinds
import TableObservation

namespace ElfDenotation.IsolatedLoad
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDocument UsefulConstruction

/-- A backed spare section emits no size update, including through other row owners. -/
theorem selected_section_size_frame (image : Image) (w : Program)
    (tables : SeparateTables image)
    (backed : SectionVersions.field image.layout.sectionRow .fileSize ≤
      w.offset.val+w.fileSize.val-image.layout.program.offset.val)
    (member : x ∈ offsetFields image w sink) :
    x.1+8 ≤ image.header.shoff.val+64*image.layout.binding.index+32 ∨
      image.header.shoff.val+64*image.layout.binding.index+40 ≤ x.1 := by
  have idxBound := (List.getElem?_eq_some_iff.mp image.layout.sectionSelected).1
  rcases List.mem_append.mp member with programMem | sectionMem
  · obtain ⟨⟨r,j⟩,mem,entry⟩ := List.mem_filterMap.mp programMem
    have jBound := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)).1
    cases moved : movedProgramOffset w r sink with
    | none => simp [moved] at entry
    | some dest =>
      simp [moved] at entry
      subst x
      unfold SeparateTables at tables
      omega
  · obtain ⟨⟨r,j⟩,mem,entry⟩ := List.mem_flatMap.mp sectionMem
    have atRow := List.mk_mem_zipIdx_iff_getElem?.mp mem
    have jBound := (List.getElem?_eq_some_iff.mp atRow).1
    dsimp only at entry
    by_cases same : j = image.layout.binding.index
    · subst j
      rw [image.layout.sectionSelected] at atRow
      cases atRow
      cases moved : movedProgramOffset w image.layout.program sink with
      | none => simp [moved] at entry
      | some dest =>
        simp [moved,dynamicSectionFields,backed] at entry
        subst x
        omega
    · simp only [beq_iff_eq, same, ↓reduceIte] at entry
      split at entry
      · simp only [List.mem_singleton] at entry
        subst x
        omega
      · simp at entry

/-- The actual selected emitted SHT row retains backed spare capacity. -/
theorem placed_section_capacity (before : DirectBoundary.Boundary src) (w : Program)
    (p : Placement src edited budget)
    (made : makePlacement src edited old width sink budget (offsetFields before.image w sink) = .ok p)
    (tables : SeparateTables before.image)
    (backed : SectionVersions.field before.image.layout.sectionRow .fileSize ≤
      w.offset.val+w.fileSize.val-before.image.layout.program.offset.val) :
    (((Schema.readRow before.image.order (sectionTable .elf64)
      (before.image.header.shoff.val+64*before.image.layout.binding.index)).run
      (emit before.image.order p)).value.map (fun row => SectionVersions.field row .fileSize)) =
      .ok (SectionVersions.field before.image.layout.sectionRow .fileSize) := by
  let base := before.image.header.shoff.val+64*before.image.layout.binding.index
  let target := emit before.image.order p
  have inside := (List.getElem?_eq_some_iff.mp before.image.layout.sectionSelected).1
  have selectedEq := (List.getElem?_eq_some_iff.mp before.image.layout.sectionSelected).2
  have sourceRow := source_section_row before before.image.layout.binding.index inside
  rw [selectedEq] at sourceRow
  change ((Schema.readRow before.image.order (sectionTable .elf64)
    (before.image.header.shoff.val+before.image.layout.binding.index*64)).run src).value = _ at sourceRow
  rw [Nat.mul_comm _ 64] at sourceRow
  have sourceFit := (source_row_wire src _ _ _ _ sourceRow).1
  change (⟨base⟩ : Span (rowSize (sectionTable .elf64))).Fits src at sourceFit
  have grows : src.size ≤ target.size := by
    change src.size ≤ p.sink+p.width
    have := p.placed
    omega
  have targetFit : (⟨base⟩ : Span (rowSize (sectionTable .elf64))).Fits target := by
    exact Nat.le_trans sourceFit grows
  have srcNatural : ((readNatural before.image.order 8 (base+32)).run src).value =
      .ok (SectionVersions.field before.image.layout.sectionRow .fileSize) := by
    rw [← readSection_size src before.image.order base sourceFit]
    rw [sourceRow]
    rfl
  have srcScalarFit : (⟨base+32⟩ : Span 8).Fits src := by
    change base+32+8 ≤ src.size
    change base+64 ≤ src.size at sourceFit
    omega
  have tgtScalarFit : (⟨base+32⟩ : Span 8).Fits target := Nat.le_trans srcScalarFit grows
  have scalarSame : ((readNatural before.image.order 8 (base+32)).run target).value =
      ((readNatural before.image.order 8 (base+32)).run src).value := by
    rw [readNatural_field _ _ _ target tgtScalarFit,readNatural_field _ _ _ src srcScalarFit]
    apply congrArg (fun bytes : Fin 8 → UInt8 => Except.ok ((scalar before.image.order 8) bytes).val)
    funext j
    have bound : base+32+j.val < src.size := by
      have small := j.isLt
      have fit : base+32+8 ≤ src.size := srcScalarFit
      omega
    have larger := Nat.lt_of_lt_of_le bound grows
    have retained := retained_byte (order := before.image.order) p bound (by
      intro u hu
      obtain ⟨x,hx,atByte⟩ := written_field p made hu
      have frame := selected_section_size_frame before.image w tables backed hx
      rw [atByte]
      dsimp [base] at *
      have := j.isLt
      omega)
    change target.byte (base+32+j.val) = _ at retained
    simpa only [Span.field,Field.getBytes,Field.index,Buffer.byte,bound,larger,↓reduceDIte] using retained
  exact (readSection_size target before.image.order base targetFit).trans (scalarSame.trans srcNatural)

end ElfDenotation.IsolatedLoad
