import SymbolChoiceSource

namespace ElfDenotation.CommonRemoval
open Growth LocalRoles RoleCore NameOnly.RuntimeCore RuntimeSymbolBindings SymbolRunpathChoice
open RuntimeTrailingRemoval SharedDynamicFormat DirectSpecification

/-- Stable removal of all paths; the names and the other tagged strings retain occurrence order. -/
def Effect (src dst : Buffer) : Prop :=
  ∃ before, SymbolRunpathChoice.observe src = .ok before ∧
    SymbolRunpathChoice.observe dst = .ok (([],before.1.2),before.2)

private theorem selector_kept (rows : List NameOnly.RuntimeCore.Dynamic) (tag : Nat) (noR : tag ≠ 15) (noRun : tag ≠ 29) :
    selector (rows.filter retained) tag = selector rows tag := by
  unfold selector
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro row _
  by_cases h : row.1.val = tag <;> simp [retained,h,noR,noRun]

private def ref (e : Entry) := e.text.map (e.row.1.val, ·)

private theorem references_read (rd : runtime file = .ok p) :
    RunpathChoice.references file = .ok (p.entries.filterMap ref) := by
  unfold runtime at rd
  cases hh : runtimeHeader file with
  | error e => simp [hh,Bind.bind,Except.bind] at rd
  | ok pair =>
    obtain ⟨o,h⟩ := pair
    cases ps : readPrograms file o h with
    | error e => simp [hh,ps,Bind.bind,Except.bind] at rd
    | ok programs =>
      simp only [hh,ps,Bind.bind,Except.bind] at rd
      have entries := runtimeEntries_of_reads hh ps rd
      simp only [RunpathChoice.references,entries,Except.map,List.filterMap_map]
      rfl

private theorem removed_refs (es : List Entry) :
    (es.filter (retained ·.row)).filterMap ref =
      (es.filterMap ref).filter (fun r => !RunpathChoice.isPath r) := by
  rw [List.filterMap_filter,List.filter_filterMap]
  congr 1
  funext e
  cases txt : e.text <;> by_cases h : e.row.1.val = 15 <;> by_cases j : e.row.1.val = 29 <;>
    simp [Option.filter,ref,txt,retained,RunpathChoice.isPath,h,j]

theorem finish (c : Context src) (ok : clear c writes = true) (frame : Framed src dst writes)
    (input : readInput dst = .ok {c.runtime with rows := c.runtime.rows.filter retained})
    (old : runtime src = .ok p)
    (new : runtime dst = .ok ⟨p.rows.filter retained,p.pool,p.entries.filter (retained ·.row)⟩) :
    Effect src dst := by
  obtain ⟨sht,data⟩ := Bool.and_eq_true_iff.mp ok
  have targetHead := head_of_input input
  have sect := SectionSymbolNames.selectAt_frame (head_of_input c.inputRead)
    targetHead c.sectionRead frame.1.ge (by
      intro i lo hi
      symm
      apply frame.2
      intro w hw
      have apart := of_decide_eq_true (List.all_eq_true.mp sht w hw)
      rcases apart with h|h <;> omega)
  have target := RuntimeSymbolSelection.select_of_reads input
    (by simpa [RuntimeSymbolSelection.address,selector_kept _ 6 (by decide) (by decide)] using c.addressRead)
    sect (by simpa [RuntimeSymbolSelection.check,frame.1,
      selector_kept _ 11 (by decide) (by decide),selector_kept _ 5 (by decide) (by decide),
      selector_kept _ 10 (by decide) (by decide)] using c.associated)
  have before := RuntimeSymbolSelection.select_of_reads c.inputRead c.addressRead c.sectionRead c.associated
  have cells := SymbolObservation.readCells_of_clear src dst _ _ _ _ _ _ writes c.cellsRead frame.1.ge
    (RuntimeSymbolSelection.poolFits_of_check c.associated) data frame.2
  change SectionSymbolNames.read dst c.layout = .ok c.cells at cells
  have sourceRefs := references_read old
  have targetRefs := references_read new
  simp only [removed_refs] at targetRefs
  let rs := p.entries.filterMap ref
  refine ⟨((rs.filter RunpathChoice.isPath,rs.filter (fun r => !RunpathChoice.isPath r)),
    c.cells.map SymbolObservation.Cell.semanticName),?_,?_⟩
  · simp only [rs,SymbolRunpathChoice.observe,RunpathChoice.observe,sourceRefs,RuntimeSymbolSelection.observeNames,
      before,c.cellsRead,Bind.bind,Except.bind,Except.map,Pure.pure,Except.pure]
  · simp [rs,SymbolRunpathChoice.observe,RunpathChoice.observe,targetRefs,RuntimeSymbolSelection.observeNames,
      target,cells,Bind.bind,Except.bind,Except.map,Pure.pure,Except.pure,List.filter_filter]

end ElfDenotation.CommonRemoval
