import SelectedHash
import SharedLoadGeometry
import RetainedSymbolCells
namespace ElfDenotation.SelectedSymbolReadback
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation SharedDocument NameOnly.RuntimeCore

/-- Introduction for the actual DYNSYM selector, retaining its real ordinal and linked pool. -/
theorem select_from_row (index : Fin image.sections.rows.length)
    (row : SectionVersions.Section) (atIndex : image.sections.rows[index.val] = row)
    (pointer : selector image.dynamic.rows 6 = .ok (some address))
    (stride : selector image.dynamic.rows 11 = .ok (some 24))
    (chosen : (List.finRange image.sections.rows.length).filter (fun i =>
      SectionVersions.field image.sections.rows[i.val] .kind == 11 &&
      SectionVersions.field image.sections.rows[i.val] .address == address) = [index])
    (linked : OwnerCatalogue.linkedPool image.sections.rows row image.dynamic.pool.address
      image.dynamic.pool.offset image.dynamic.pool.size = .ok pool)
    (valid : (SectionVersions.field row .entrySize == 24 &&
      SectionVersions.field row .fileSize%24 == 0 && 0 < SectionVersions.field row .fileSize) = true)
    (extent : Extent target image.programs)
    (mapped : mapExtent target image.programs address (SectionVersions.field row .fileSize) = .ok extent)
    (sameOffset : extent.offset = SectionVersions.field row .offset)
    (zero : ∀ i : Fin 24, target.byte (extent.offset+i.val) = 0) :
    ∃ table, SelectedSymbols.select target image = .ok table ∧ table.sectionIndex = index.val ∧
      table.poolIndex = pool.index ∧ table.offset = extent.offset ∧
      table.count = SectionVersions.field row .fileSize/24 := by
  subst row
  have zeros : (List.finRange 24).all (fun i => target.byte (extent.offset+i.val) == 0) = true := by
    simp only [List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq]
    exact zero
  have positive : 0 < SectionVersions.field image.sections.rows[index.val] .fileSize/24 := by
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
    omega
  have bounded : extent.offset+(SectionVersions.field image.sections.rows[index.val] .fileSize/24)*24 ≤ target.size := by
    have fields := (mapExtent_fields mapped).2
    have fits := extent.fits
    rw [fields] at fits
    exact (Nat.add_le_add_left (Nat.div_mul_le_self _ 24) _).trans fits
  let table : SelectedSymbols.Table target := ⟨index.val,pool.index,extent.offset,
    SectionVersions.field image.sections.rows[index.val] .fileSize/24,bounded,positive,zero⟩
  refine ⟨table,?_,rfl,rfl,rfl,rfl⟩
  unfold SelectedSymbols.select
  simp only [Fin.getElem_fin]
  simp only [pointer,stride,chosen,linked,valid,require,beq_self_eq_true,↓reduceIte,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [SharedLoadGeometry.attach_ok _ mapped]
  have zero' : ∀ i : Fin 24, target.byte (SectionVersions.field image.sections.rows[index.val] .offset+i.val) = 0 := by
    simpa only [← sameOffset] using zero
  simp [sameOffset,zero',table]
end ElfDenotation.SelectedSymbolReadback
