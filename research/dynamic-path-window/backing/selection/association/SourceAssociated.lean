import OwnedSectionSource

namespace ElfDenotation.UsefulConstruction
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedFormat
open NameOnly.RuntimeCore SectionVersions SharedDocument

theorem source_associated_facts (before : DirectBoundary.Boundary source) :
    ∃ dynamic pool : Editor.Selection,
      dynamic.index = before.image.layout.binding.index ∧
      dynamic.row = before.image.layout.sectionRow ∧
      AssociatedDynamic.resolve source before.image.sections.rows = .ok (dynamic,pool) ∧
      (before.image.sections.rows.zipIdx.filter fun item => field item.1 .kind == 6) =
        [(dynamic.row,dynamic.index)] ∧
      before.image.sections.rows[dynamic.index]? = some dynamic.row ∧
      field dynamic.row .kind = 6 ∧
      before.image.sections.rows[pool.index]? = some pool.row ∧
      pool.index = field dynamic.row .link ∧
      field pool.row .kind = 3 ∧
      field pool.row .address = before.image.dynamic.pool.address ∧
      field pool.row .offset = before.image.dynamic.pool.offset ∧
      field pool.row .fileSize = before.image.dynamic.pool.size ∧
      0 < field pool.row .fileSize ∧
      field pool.row .offset+field pool.row .fileSize ≤ source.size ∧
      field pool.row .offset+field pool.row .fileSize ≤ 2^64 ∧
      source.byte (field pool.row .offset) = 0 ∧
      source.byte (field pool.row .offset+field pool.row .fileSize-1) = 0 ∧
      0 < field dynamic.row .fileSize ∧
      field dynamic.row .offset+field dynamic.row .fileSize ≤ source.size ∧
      field dynamic.row .offset+field dynamic.row .fileSize ≤ 2^64 ∧
      field dynamic.row .fileSize%16 = 0 ∧ field dynamic.row .entrySize = 16 := by
  obtain ⟨table,_,rowsEq,namesEq,bindingsEq⟩ := source_owned_table before
  rw [rowsEq,namesEq] at bindingsEq
  obtain ⟨dynamic,pool,_,resolved,address,offset,size,_,bindings,_⟩ := ownedBindings_observed _ bindingsEq
  obtain ⟨unique,poolRow,link,checked,initial,dynamicFacts⟩ := resolve_observed resolved
  obtain ⟨kind,positive,bounded,representable,terminal⟩ := checkPool_facts checked
  have member : (dynamic.row,dynamic.index) ∈ before.image.sections.rows.zipIdx.filter
      (fun item => field item.1 .kind == 6) := by rw [unique]; simp
  have pair := List.mem_filter.mp member
  have dynamicRow : before.image.sections.rows[dynamic.index]? = some dynamic.row := by
    simpa only [List.mk_mem_zipIdx_iff_getElem?] using pair.1
  have bindingEq : before.image.layout.binding = ⟨dynamic.index,.dynamic⟩ := by
    have registered : (⟨dynamic.index,.dynamic⟩ : SharedSectionFormat.Binding) ∈
        before.image.sections.bindings := by rw [bindings]; simp
    have selected : (⟨dynamic.index,.dynamic⟩ : SharedSectionFormat.Binding) ∈
        before.image.sections.bindings.filter (fun row => row.role == .dynamic) :=
      List.mem_filter.mpr ⟨registered,rfl⟩
    rw [before.image.layout.bindingSelected] at selected
    exact (List.mem_singleton.mp selected).symm
  have rowEq : before.image.layout.sectionRow = dynamic.row := by
    have selected := before.image.layout.sectionSelected
    rw [bindingEq] at selected
    exact Option.some.inj (selected.symm.trans dynamicRow)
  exact ⟨dynamic,pool,(congrArg SharedSectionFormat.Binding.index bindingEq).symm,rowEq.symm,
    resolved,unique,dynamicRow,beq_iff_eq.mp pair.2,poolRow,link,
    kind,address,offset,size,positive,bounded,representable,initial,terminal,dynamicFacts⟩
end ElfDenotation.UsefulConstruction
