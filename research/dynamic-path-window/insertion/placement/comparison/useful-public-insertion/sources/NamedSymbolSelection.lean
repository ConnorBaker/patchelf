import NamedSectionLayout
import NamedSymbolMapping
import NamedDynsymSections
import SelectedSymbolReadback
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapInsertion VersionWindowReplay SectionVersions NamedSectionTable

theorem named_symbol_select
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (resource : SymbolResources c) (sep : UsefulSuccess.noSectionOverlap before.image = true)
    (word : source.size ≤ 2^64) (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (image : Image)
    (shape : List.Forall₂ (GapLoadGeometry.LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx image.programs)
    (facts : PreparedPathMeaning before desired edited)
    (comp : RenderedDynamic edited.pool edited.dynamicPlans (pathReferenceValue allocation before))
    (rows : image.dynamic.rows = comp.entries.map Entry.row)
    (sections : image.sections = NamedSectionTable.payload before (versionLocations c).1 (versionLocations c).2)
    (pool : image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩) :
    ∃ table, SelectedSymbols.select (w.emit source) image = .ok table ∧
      table.sectionIndex = before.symbols.sectionIndex ∧ table.poolIndex = before.symbols.poolIndex ∧
      table.offset = before.symbols.offset ∧ table.count = before.symbols.count := by
  obtain ⟨address,i,oldPool,oldExtent,ptr,stride,chosen,link,valid,mapped,atOffset,oldTable⟩ :=
    symbol_selection_source before.symbolsRead
  simp only [Prod.mk.injEq] at oldTable
  have divides := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
  obtain ⟨extent,read,atTable,zero⟩ := symbol_mapping c resource w scheduled shape ptr oldExtent mapped oldTable.2.2.1
    oldTable.2.2.2 (beq_iff_eq.mp divides)
  let Elect (rs : List Section) := ∃ j : Fin rs.length,
      (List.finRange rs.length).filter (fun k => field (rs.get k) .kind == 11 &&
        field (rs.get k) .address == address) = [j] ∧
      j.val = i.val ∧ rs.get j = before.image.sections.rows[i]
  have elected : Elect image.sections.rows := by
    rw [sections]
    exact dynsym_filter_transport before _ _ i chosen
  obtain ⟨j,select,jval,row⟩ := elected
  have linked := linked_pool_transport before sep (association_resources c w scheduled word) link
  have sel (k : Nat) (k1 : k ≠ 15 ∧ k ≠ 29) (k2 : k ≠ 5 ∧ k ≠ 10) :
      selector image.dynamic.rows k = selector before.image.dynamic.rows k := by
    rw [rows,PathDynamicLaws.rendered_retained_selector facts comp _ k1 k2]
  obtain ⟨table,selected,ti,pi,off,count⟩ := SelectedSymbolReadback.select_from_row j _ row
    ((sel 6 (by decide) (by decide)).trans ptr) ((sel 11 (by decide) (by decide)).trans stride)
    select (by rw [sections,pool]; exact linked) valid extent read (atTable.trans (oldTable.2.2.1.trans atOffset)) zero
  exact ⟨table,selected,ti.trans (jval.trans oldTable.1.symm),pi.trans oldTable.2.1.symm,off.trans atTable,
    count.trans oldTable.2.2.2.symm⟩
end ElfDenotation.TypedGapInsertion
