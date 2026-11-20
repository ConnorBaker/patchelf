import StableRemoval
import RuntimeSymbolBranches
import SymbolChoiceSource
namespace ElfDenotation.AppendedRemoval
open Growth LocalRoles RoleCore SymbolObservation RuntimeSymbolBindings SymbolRunpathChoice
open NameOnly.RuntimeCore RuntimeTrailingRemoval SharedDynamicFormat

theorem narrow (c : Context src) (ok : clear c writes = true) (atSlot : (slot c.runtime,16) ∈ writes) :
    clear c [(slot c.runtime,8)] = true := by
  have smaller {a n off : Nat} (h : Apart a n off 16) : Apart a n off 8 := by rcases h with h|h <;> unfold Apart <;> omega
  obtain ⟨sht,data⟩ := Bool.and_eq_true_iff.mp ok
  have table := of_decide_eq_true (List.all_eq_true.mp sht _ atSlot)
  obtain ⟨rows,names⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp data _ atSlot)
  simp only [clear,dataClear,List.all_cons,List.all_nil,Bool.and_true, Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨smaller table,smaller (of_decide_eq_true rows),?_⟩
  exact List.all_eq_true.mpr fun cell hc => decide_eq_true (smaller (of_decide_eq_true (List.all_eq_true.mp names cell hc)))

theorem context (c : Context src) (ok : clear c writes = true) (atSlot : (slot c.runtime,16) ∈ writes)
    (frame : Framed src dst writes) (input : readInput dst = .ok (append c.runtime i)) :
    ∃ fresh : Context dst, fresh.runtime = append c.runtime i ∧ clear fresh [(slot c.runtime,8)] = true := by
  obtain ⟨sht,data⟩ := Bool.and_eq_true_iff.mp ok
  have sect := SectionSymbolNames.selectAt_frame (head_of_input c.inputRead)
    (by simpa only [append] using head_of_input input) c.sectionRead frame.1.ge (by
      intro j lo hi; symm; apply frame.2; intro w member
      rcases of_decide_eq_true (List.all_eq_true.mp sht w member) with h|h <;> omega)
  have cells := readCells_of_clear src dst _ _ _ _ _ _ writes c.cellsRead frame.1.ge
    (RuntimeSymbolSelection.poolFits_of_check c.associated) data frame.2
  refine ⟨⟨append c.runtime i,c.address,c.layout,c.cells,input,
    (RuntimeSymbolSelection.address_append ..).trans c.addressRead,sect,?_,cells⟩,rfl,narrow c ok atSlot⟩
  rw [frame.1,RuntimeSymbolSelection.check_append]; exact c.associated

/-- The inverse only requires old resources that justified the row insertion. The full-cell
    protection in the setter also protects the trailing tag's smaller write. -/
theorem plan (c : Context src) (ok : clear c writes = true) (atSlot : (slot c.runtime,16) ∈ writes)
    (frame : Framed src dst writes) (input : readInput dst = .ok (append c.runtime i))
    (got : decode owners dst c.runtime.order c.runtime.programs = .ok payload)
    (pool : payload.pool = oldPool)
    (pathless : ∀ r ∈ c.runtime.rows, retained r = true)
    (nonzero : ∀ r ∈ c.runtime.rows, r.1.val ≠ 0)
    (capacity : c.runtime.rows.length < c.runtime.owner.fileSize.val/16)
    (headerFit : 64 ≤ src.size) (fits : slot c.runtime+16 ≤ src.size) (header : 64 ≤ slot c.runtime)
    (pht : Apart c.runtime.header.phoff.val (c.runtime.header.phnum.val*56) (slot c.runtime) 16)
    (str : Apart oldPool.offset oldPool.size (slot c.runtime) 16) :
    Nonempty (CommonRemoval.Plan dst) := by
  obtain ⟨fresh,eq,clear⟩ := context c ok atSlot frame input
  have rows := Except.ok.inj ((decode_sound owners got).1.symm.trans (CommonRemoval.stages input).2.2.2)
  have smaller {a n off : Nat} (h : Apart a n off 16) : Apart a n off 8 := by rcases h with h|h <;> unfold Apart <;> omega
  refine ⟨.trailing fresh payload c.runtime.rows (RuntimeSlot.pathRow i) (eq ▸ got) ?_ ?_⟩
  · rw [eq]
    exact ⟨rows,Or.inr rfl,pathless,nonzero,capacity,frame.1 ▸ headerFit,frame.1 ▸ fits,header,
      smaller pht,pool ▸ smaller str⟩
  · simpa only [CommonRemoval.lastWrites,eq,append,slot] using clear
end ElfDenotation.AppendedRemoval
